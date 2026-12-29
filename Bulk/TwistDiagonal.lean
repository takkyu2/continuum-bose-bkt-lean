module

public import Gas.Sandwich
public import Bulk.Scatter
public import Bulk.TwistModel
import Bulk.UnfoldHeat
public import Bulk.Cut
public import Bulk.GasLimitPartition

/-! # The diagonal trace with a three-component twist on the time grid -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal Nat

namespace Bulk.Vector

open Limit Block Cut BoseGas2D.Gas.Phase

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n m j : ℕ}

def level (z : Space) (L : ℝ) {n : ℕ} (A : Fin n → Space) :=
  ∑ i, (z 0 * A i 0 + z 1 * A i 1 + z 2 * A i 2) / L

@[fun_prop] theorem measurable_level (z : Space) (L : ℝ) :
    Measurable (level z L (n := n)) := by unfold level; fun_prop

theorem level_move (z : Space) (hL : 0 < L) (g : Move n) (A : Fin n → Space) :
    level z L (move L g A) = level z L A + projected z g.shift := by
  unfold level projected
  rw [Fin.sum_univ_three, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Equiv.sum_comp g.perm (fun i => (z 0 * A i 0 + z 1 * A i 1 + z 2 * A i 2) / L),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [move, PiLp.add_apply, Unfold.period_apply]
  field_simp
  ring

def tariff (z : Space) {n : ℕ} (u : Fin n → Fin 3 → ℤ) := loss (projected z u)

theorem isWeight_tariff (z : Space) : IsWeight (tariff z (n := n)) := by
  refine ⟨2,by norm_num,fun u => ?_⟩
  rw [abs_of_nonneg (show 0 ≤ tariff z u from loss_nonneg _)]
  have h := Complex.abs_re_le_norm (wave (projected z u))
  rw [norm_wave, abs_le] at h
  unfold tariff loss
  linarith [one_le_windFactor u]

abbrev timeSlice (v : Space → ℝ≥0∞) (L T : ℝ) (m j n : ℕ) :=
  gridKernel (energy v L m (ι := Fin n)) (1/T/((j:ℝ)+1)) j

def diagonal (v : Space → ℝ≥0∞) (L T : ℝ) (m j n : ℕ)
    (f : (Fin n → Fin 3 → ℤ) → ℝ) :=
  ∫⁻ A, ∑' g : Move n, armsKernel v L T m j (j+1) A (move L g A) *
    ENNReal.ofReal (f g.shift) ∂cellVol L n

theorem diagonal_eq (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    (m j : ℕ) {f : (Fin n → Fin 3 → ℤ) → ℝ} (hf : IsWeight f) (h0 : ∀ u, 0 ≤ f u) :
    diagonal v L T m j n f =
      (n ! : ℝ≥0∞) * ENNReal.ofReal (closedSum L n f (timeSlice v L T m j n)) := by
  have := isFiniteMeasure_cellVol hL n
  have ht : 0 < 1/T := one_div_pos.mpr hT
  have h := sum_tsum_lintegral (fun π => isFrame_closed hL n π)
    (isDominated_gridKernel hv L ht m j) hL ht hf h0
  have hA : ∀ g : Move n, Measurable fun A => armsKernel v L T m j (j+1) A (move L g A) :=
    fun g => (isInvariant_arms hv L hT m j (j+1)).measurable.comp
      (measurable_id.prodMk (measurable_move L g))
  have hm (g : Move n) : Measurable fun A => armsKernel v L T m j (j+1) A (move L g A) *
      ENNReal.ofReal (f g.shift) := (hA g).mul_const _
  have hF := isFold_move hL n
  rw [closedSum, ← inv_factorial_mul_ofReal, ← mul_assoc, ENNReal.mul_inv_cancel hF.ne_zero
    hF.ne_top, one_mul, timeSlice, ← h, diagonal, lintegral_tsum (fun g => (hm g).aemeasurable)]
  simp_rw [lintegral_mul_const _ (hA _)]
  rw [tsum_move]
  rfl

abbrev P (v : Space → ℝ≥0∞) (L T : ℝ) (m j n : ℕ) (s : ℕ) :=
  mass (move (n := n) L) (armsKernel v L T m j s)

theorem finite (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j n s : ℕ)
    (A B : Fin n → Space) : P v L T m j n s A B ≠ ∞ :=
  tsum_gridKernel_ne_top hv hL (by positivity : 0 < 1 / T / ((j : ℝ) + 1)) m (s-1) A B

theorem plain (v : Space → ℝ≥0∞) (L T : ℝ) (m j n : ℕ) :
    diagonal v L T m j n (fun _ => 1) =
      ∫⁻ A, P v L T m j n (j+1) A A ∂cellVol L n := by
  simp [diagonal,P,mass]

end Bulk.Vector

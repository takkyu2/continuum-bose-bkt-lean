module

public import Gas.Middle
public import BoseGas2D.Gas.WaitLowerTorus
public import BoseGas2D.Gas.WaitUpperStep
import BoseGas2D.Gas.CutKernel

/-! # One tilted step of the actual gas on the torus -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Gauge

open Chessboard RareArms
open LoopBounds (pheat pheat_sub_comm)
open WaitLower (gk wt)
open WaitUpper (tiltHeat measurable_tiltHeat lintegral_tiltHeat)

abbrev boxM (L : ℝ) := (volume : Measure Plane).restrict (cell L)

variable {v : ℝ → ℝ≥0∞} {L h : ℝ} {n m : ℕ} {f : Plane → ℝ}

def total (f : Plane → ℝ) (X : Fin n → Plane) : ℝ := ∑ i, f (X i)

lemma total_perm (f : Plane → ℝ) (π : Equiv.Perm (Fin n)) (X : Fin n → Plane) :
    total f (X ∘ π) = total f X := Equiv.sum_comp π fun i => f (X i)

theorem weight (hv : Measurable v) (L h : ℝ) (m n : ℕ) :
    IsWeight (wt v L h m : (Fin n → Plane) → ℝ≥0∞) :=
  ⟨WaitLower.measurable_wt hv L h m n,WaitLower.wt_perm hv⟩

def step (hv : Measurable v) (L h : ℝ) (m n : ℕ) : ConfKer (boxM L) n :=
  ⟨gk hv L h m n,WaitLower.equi_gk hv⟩

def bent (hv : Measurable v) (L h : ℝ) (m n : ℕ) (hf : Measurable f) : ConfKer (boxM L) n :=
  rootKer (boxM L) (weight hv L h m n) (measurable_tiltHeat L h hf)

theorem reverse_step (hv : Measurable v) (L h : ℝ) (m n : ℕ) :
    Related (fun X => -h * energy v L m X) (step hv L h m n) (star (step hv L h m n)) := by
  intro X Y
  rw [star_val]
  change (gk hv L h m n).1 X Y = _ * (gk hv L h m n).1 Y X
  rw [WaitLower.gk_apply,WaitLower.gk_apply,WaitLower.freeT_apply,WaitLower.freeT_apply]
  simp_rw [fun i => pheat_sub_comm L h (X i) (Y i)]
  change E _ * _ = E _ * (E _ * _)
  rw [← mul_assoc,← E_add,sub_add_cancel]

theorem reverse_grid (hv : Measurable v) (hh : 0 < h) (p : ℕ)
    (hmin : h*(n^2*m) ≤ 1/2) (X Y : Fin n → Plane) :
    avg (dyadicPow p (step hv L h m n)) X Y ≤ 2 * avg (dyadicPow p (step hv L h m n)) Y X := by
  refine reverse_le (reverse_step hv L h m n)
    (fun π Z => by rw [(Slab.isPotential_energy hv L m).symm π]) (fun U Z => ?_) p X Y
  rw [← ENNReal.ofReal_ofNat 2]
  refine ENNReal.ofReal_le_ofReal (le_trans (Real.exp_le_exp.mpr ?_) LoopBounds.exp_half_le_two)
  nlinarith [Unfold.energy_nonneg v L m U,Cut.energy_le v L m Z]

theorem related_bent (hv : Measurable v) (L h : ℝ) (m n : ℕ) (hf : Measurable f) :
    Related (total f) (bent hv L h m n hf) (step hv L h m n) := by
  intro X Y
  change wt v L h m X * (∏ i, tiltHeat L h f (X i) (Y i)) =
    E (total f X-total f Y) * (wt v L h m X * ∏ i, pheat L h (Y i - X i))
  simp only [tiltHeat,Finset.prod_mul_distrib,total,sub_eq_add_neg,← Finset.sum_neg_distrib]
  rw [E_add,E,E,Real.exp_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  ring

theorem measurable_two (hL : 0 < L) (hh : 0 < h) (hf : Measurable f) :
    Measurable (Function.uncurry (tiltStep L h f)) := by
  have hm := measurable_tiltHeat L h hf
  have hmeas : Measurable (fun q : Plane × Plane =>
      ∫⁻ z in cell L, tiltHeat L h f q.1 z * tiltHeat L h f q.2 z) :=
    Measurable.lintegral_prod_right' (f := fun q : (Plane × Plane) × Plane =>
      tiltHeat L h f q.1.1 q.2 * tiltHeat L h f q.1.2 q.2)
      ((hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
       (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  simp_rw [lintegral_tiltHeat hL hh] at hmeas
  exact hmeas

theorem bent_product (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (m n : ℕ) (hf : Measurable f) :
    bent hv L h m n hf * star (bent hv L h m n hf) =
      stepKer (boxM L) (weight hv L h m n) (measurable_two hL hh hf) :=
  rootKer_mul_star _ _ _ (lintegral_tiltHeat hL hh f)

end BoseGas2D.Gas.Gauge

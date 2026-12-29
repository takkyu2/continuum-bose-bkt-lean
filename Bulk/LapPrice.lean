module

public import Bulk.TagUpper
public import Bulk.ChainSumsAux

/-! # The Gaussian expense of a large displacement per step -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lap

open MeasureTheory Filter Topology Set Limit Tag
open BoseGas2D.Gas (pairSum part orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T ρ D A : ℝ} {n : ℕ}

def breach (L q : ℝ) (k : ℕ) (w : Fin 3 → ℤ) : Prop :=
  q*k < ‖period L w‖

def speed (A D T : ℝ) := 1 + 8*(A+D+1)/T

lemma speed_pos (hA : 0 ≤ A) (hD : 0 < D) (hT : 0 < T) : 0 < speed A D T := by
  unfold speed; positivity

lemma unit_period (hL : 0 ≤ L) {u : Fin 3 → ℤ} (hu : u ≠ 0) : L ≤ ‖period L u‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  have h1 : (1 : ℝ) ≤ |(u i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hn := abs_apply_le_norm (period L u) i
  rw [period_coord,abs_mul,abs_of_nonneg hL] at hn
  exact (le_mul_of_one_le_right hL h1).trans hn

lemma rate (hA : 0 ≤ A) (hD : 0 < D) (hT : 0 < T) (hL : 0 < L) {k : ℕ} (hk : 0 < k)
    {w : Fin 3 → ℤ} (hw : breach L (speed A D T) k w) :
    A*k + D*L + k ≤ ‖period L w‖^2 / (8*((k:ℝ)*(1/T))) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hq := speed_pos hA hD hT
  have hw' : w ≠ 0 := by
    rintro rfl
    simp [breach,Unfold.period_zero,not_lt_of_ge (mul_pos hq hk').le] at hw
  have h1 := unit_period hL.le hw'
  let r := ‖period L w‖
  change speed A D T * k < r at hw
  have h2 : (k:ℝ) ≤ r := by
    refine le_trans ?_ hw.le
    exact le_mul_of_one_le_left hk'.le (by unfold speed; exact le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ (A+D+1)*r := by
      change L ≤ r at h1
      nlinarith [mul_le_mul_of_nonneg_left h2 hA, mul_le_mul_of_nonneg_left h1 hD.le]
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity)]
      change _ ≤ r^2
      rw [sq,show (A+D+1)*r * (8*((k:ℝ)*(1/T))) = (8*(A+D+1)/T*k)*r by ring]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hk'.le).trans hw.le)
        (norm_nonneg _)

def enlarge : ℝ := 2 ^ (3/2:ℝ)

lemma enlarge_pos : 0 < enlarge := by unfold enlarge;positivity

lemma split_heat {t : ℝ} (ht : 0 < t) (z : Space) :
    heat t z = enlarge * Real.exp (-(‖z‖^2/(8*t))) * heat (2*t) z := by
  have hpi := Real.pi_pos
  have he : -(‖z‖^2/(8*t)) + -‖z‖^2/(4*(2*t)) = -‖z‖^2/(4*t) := by ring
  unfold heat enlarge
  rw [show 4*Real.pi*(2*t) = 2*(4*Real.pi*t) by ring,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  rw [← he,Real.exp_add]
  have h2 : 0 < (2:ℝ)^(3/2:ℝ) := by positivity
  field_simp

lemma expense (hA : 0 < A) (hD : 0 < D) (hT : 0 < T) (hL : 0 < L) {k : ℕ} (hk : 0 < k)
    {w : Fin 3 → ℤ} (hw : breach L (speed (max 0 (Real.log A)) D T) k w) :
    heat (k*(1/T)) (period L w) * A^k ≤
    enlarge * Real.exp (-(D*L) - k) * heat (2*(k*(1/T))) (period L w) := by
  have hr := rate (le_max_left 0 (Real.log A)) hD hT hL hk hw
  have hx := mul_le_mul_of_nonneg_right (le_max_right 0 (Real.log A)) (Nat.cast_nonneg k)
  rw [split_heat (by positivity),mul_right_comm, mul_assoc enlarge _ (A^k)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ enlarge_pos.le)
    (LoopBounds.heat_nonneg (by positivity) _)
  rw [← Real.exp_log hA,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith

end Bulk.Lap

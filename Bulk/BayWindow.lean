module

public import Bulk.BaySlice

/-! # Heat on a diffusive neighborhood and its complement -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}

lemma tail (hs : 0 < s) (hst : s ≤ t) (hy : 16*√t ≤ ‖Y‖) :
    Bulk.heat s Y ≤ 1/8 * Bulk.heat (2*s) Y := by
  have ht := hs.trans_le hst
  have h₁ : 32 ≤ ‖Y‖^2 / (8*s) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt ht.le, pow_le_pow_left₀ (by positivity) hy 2]
  have h₂ : 32 ≤ Real.exp (‖Y‖^2 / (8*s)) := by
    linarith [Real.add_one_le_exp (‖Y‖^2 / (8*s))]
  nlinarith [FreePaths.heat_wider hs Y, Unfold.heat_nonneg hs Y]

lemma far (hs : 0 < s) (hst : s ≤ t) (hF : ∀ y, F y ≤ 1)
    (hY : ∀ y, F y ≠ 0 → 16*√t ≤ ‖y-p‖) :
    (∫⁻ y, walk s p y * F y) ≤ ENNReal.ofReal (1/8) := by
  refine le_trans (b:=∫⁻ y, ENNReal.ofReal (1/8) * walk (2*s) p y) (lintegral_mono fun y => ?_) ?_
  · by_cases hy : F y = 0
    · simp [hy]
    refine (mul_le_mul_right (hF y) (walk s p y)).trans ?_
    rw [mul_one,walk,walk,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/8)]
    exact ENNReal.ofReal_le_ofReal (tail hs hst (hY y hy))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,walk_int (by positivity),mul_one]

def floorRate (R : ℝ) := (4*Real.pi)^(-(3/2:ℝ)) * Real.exp (-2 * (20+R)^2)

lemma floorRate_pos (R : ℝ) : 0 < floorRate R := by unfold floorRate; positivity

lemma heat_floor (hs : 0 < s) (hst : s ≤ t) (hts : t/8 ≤ s) {R : ℝ}
    (hy : ‖Y‖ ≤ (20+R)*√t) :
    floorRate R / (t*√t) ≤ Bulk.heat s Y := by
  have ht := hs.trans_le hst
  have ha : (4*Real.pi)^(-(3/2:ℝ))/(t*√t) = (4*Real.pi*t)^(-(3/2:ℝ)) := by
    rw [Real.mul_rpow (by positivity) ht.le,Real.rpow_neg ht.le,
      show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add ht,Real.rpow_one,← Real.sqrt_eq_rpow,
      div_eq_mul_inv]
  have hb : -2 * (20+R)^2 ≤ -‖Y‖^2 / (4*s) := by
    rw [le_div_iff₀ (by positivity)]
    have he := pow_le_pow_left₀ (norm_nonneg _) hy 2
    rw [mul_pow,Real.sq_sqrt ht.le] at he
    nlinarith [mul_le_mul_of_nonneg_left hts (sq_nonneg (20+R))]
  rw [floorRate,mul_div_right_comm,ha,Bulk.heat]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity)
    (mul_le_mul_of_nonneg_left hst (by positivity)) (by norm_num))
    (Real.exp_le_exp.mpr hb) (by positivity) (by positivity)

end Bulk.Bay

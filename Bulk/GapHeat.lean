module

public import Bulk.GapPoint
public import Bulk.FreePathsWalk
public import Bulk.SurviveIsPiece

/-! # One inverse square of the endpoint separation suffices -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gap

open MeasureTheory Set Classical DefectBound
open scoped ENNReal
open Unfold
variable {v : Space → ℝ≥0∞} {L h s t u ζ δ B ρ : ℝ} {m n j : ℕ} {a a' z z' : Space}


lemma short (ht : 0 < t) (hz : 0 < ζ) {x : Space} (hx : ζ/4 ≤ ‖x‖) :
    heat t x ≤ 64/ζ^2 * (√t)⁻¹ := by
  have he : Real.exp (-‖x‖^2/(4*t)) ≤ 64*t/ζ^2 := by
    rw [neg_div,Real.exp_neg,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (‖x‖^2/(4*t)))
      (show 0 ≤ 64*t by positivity)
    refine le_trans ?_ h0
    have h1 : 64*t*(‖x‖^2/(4*t)+1) = 16*‖x‖^2 + 64*t := by field_simp; ring
    rw [h1]
    nlinarith [sq_nonneg (‖x‖ - ζ/4)]
  have hk : (4 * Real.pi * t) ^ (-(3/2:ℝ)) ≤ t ^ (-(3/2:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ht (by nlinarith [Real.pi_gt_three]) (by norm_num)
  refine (mul_le_mul hk he (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [Real.rpow_neg ht.le,show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add ht,
    Real.rpow_one,← Real.sqrt_eq_rpow]
  field_simp

lemma long (hu : δ/4 ≤ u) (hs : 0 < s) (hB : 1 ≤ B)
    (hd : s^2/B ≤ δ) (ha : ‖z-a‖ ≤ 6*s) (x : Space) :
    heat u x ≤ 8 * Real.exp (9*B) * heat δ (z-a) := by
  have hb : 0 < B := by linarith
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hd
  refine (FreePaths.heat_le_inv (by linarith : 0 < u) x).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Survive.heat_lower hB hs hd ha) (by positivity))
  have eq : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    norm_num
  refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 4 * Real.pi * (δ/4))
    (mul_le_mul_of_nonneg_left hu (by positivity)) (by norm_num : -(3/2:ℝ) ≤ 0)).trans_eq ?_
  rw [show 4 * Real.pi * (δ/4) = (4:ℝ)⁻¹ * (4 * Real.pi * δ) by ring,
    Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by norm_num),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4), eq, inv_inv,Real.exp_neg]
  field_simp

def far (t u ζ : ℝ) (a z y : Space) : Prop :=
  if t ≤ u then ζ/4 ≤ ‖y-a‖ else ζ/4 ≤ ‖z-y‖

def scale (B ζ : ℝ) := 512*Real.exp (9*B)/ζ^2

def rate (t u : ℝ) := (√t)⁻¹ + (√u)⁻¹

lemma bound (ht : 0 < t) (hu : 0 < u) (hs : 0 < s) (hB : 1 ≤ B)
    (hd : s^2/B ≤ t+u) (ha : ‖z-a‖ ≤ 6*s) (hz : 0 < ζ) {y : Space} (hy : far t u ζ a z y) :
    heat t (y-a) * heat u (z-y) ≤ scale B ζ * rate t u * heat (t+u) (z-a) := by
  have hH := Unfold.heat_nonneg (add_pos ht hu) (z-a)
  by_cases h : t ≤ u
  · rw [far,if_pos h] at hy
    refine (mul_le_mul (short ht hz hy) (long (by linarith) hs hB hd ha _)
      (Unfold.heat_nonneg hu _) (by positivity)).trans ?_
    unfold scale rate
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity : 0 ≤ (√u)⁻¹)) (by positivity)) hH)
    ring
  rw [far,if_neg h] at hy
  rw [mul_comm]
  refine (mul_le_mul (short hu hz hy) (long (by linarith) hs hB hd ha _)
    (Unfold.heat_nonneg ht _) (by positivity)).trans ?_
  unfold scale rate
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by positivity : 0 ≤ (√t)⁻¹)) (by positivity)) hH)
  ring

end Bulk.Gap

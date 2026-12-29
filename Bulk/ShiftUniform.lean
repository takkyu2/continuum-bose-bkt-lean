module

public import Bulk.ShiftNarrow

/-! # Explicit density and temperature cost of the single-cut estimate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Classical
open scoped ENNReal
open Bulk.Cut

variable {a ρ L T r : ℝ}

def slope (a : ℝ) := (108 + 1152/share)/a

lemma slope_pos (ha : 0 < a) : 0 < slope a := by
  have := share_pos
  unfold slope
  positivity

lemma scale_price (ha : 0 < a) (hρ : 0 < ρ) (hT : 0 < T) (hL : 0 < L) (r : ℝ) :
    share/108 * Real.exp (-(slope a*(1+ρ/T+r^2/L))) / (Real.sqrt L)^3 ≤
    fraction a (width ρ T) * Real.exp (-(12/a*r^2/L)) / (Real.sqrt L)^3 := by
  have hs := share_pos
  unfold fraction
  rw [mul_assoc,← Real.exp_add]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (by positivity)) (by positivity)
  let D := width ρ T
  have he : D^2 = 48/share*(ρ/T) := by
    unfold D width
    rw [Real.sq_sqrt (by positivity)]
    ring
  have h : 12*(2+D)^2 + 12*(r^2/L) ≤ (108+1152/share)*(1+ρ/T+r^2/L) := by
    have h0 : 0 ≤ ρ/T := by positivity
    have h1 : 0 ≤ r^2/L := by positivity
    have h2 : 0 ≤ 1152/share*(1+r^2/L) := by positivity
    simp only [div_eq_mul_inv] at he h0 h1 h2 ⊢
    linarith only [he,sq_nonneg (2-D),h0,h1,h2]
  have hb := div_le_div_of_nonneg_right h ha.le
  unfold slope
  unfold D at hb
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb]

end Bulk.RelayShift

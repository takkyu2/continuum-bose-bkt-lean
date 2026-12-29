module

public import Mathlib

/-! # A tangent estimate including the zero branch -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire



open Real Set

private lemma log_tangent_aux {x a : ℝ} (hx : 0 < x) (ha : a ≤ 1) (hax : a ≤ x) :
    (x + a) * log x ≥ (1 + a) * (x - 1) := by
  let f := fun y => (y + a) * log y - (1 + a) * (y - 1)
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt f (log y + a * (y⁻¹ - 1)) y := by
    convert (((hasDerivAt_id' y).add_const a).mul (Real.hasDerivAt_log hy.ne')).sub
      (((hasDerivAt_id' y).sub_const 1).const_mul (1+a)) using 1
    field_simp; ring
  have h1 : f 1 = 0 := by simp [f]
  have hf : f 1 ≤ f x := by
    rcases le_total 1 x with h | h
    · have p (y) (hy : y ∈ Icc 1 x) : 0 < y := zero_lt_one.trans_le hy.1
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 x)
        (fun y hy => (hd _ (p y hy)).continuousAt.continuousWithinAt)
        (fun y hy => (hd _ (p y (interior_subset hy))).differentiableAt.differentiableWithinAt)
        ?_ (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
      intro y hy
      have hy' := interior_subset hy
      have hy0 := p y hy'
      rw [(hd _ hy0).deriv]
      nlinarith [Real.one_sub_inv_le_log_of_pos hy0,
        mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hy'.1))]
    · have p (y) (hy : y ∈ Icc x 1) : 0 < y := hx.trans_le hy.1
      refine antitoneOn_of_deriv_nonpos (convex_Icc x 1)
        (fun y hy => (hd _ (p y hy)).continuousAt.continuousWithinAt)
        (fun y hy => (hd _ (p y (interior_subset hy))).differentiableAt.differentiableWithinAt)
        ?_ (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
      intro y hy
      have hy' := interior_subset hy
      have hy0 := p y hy'
      rw [(hd _ hy0).deriv]
      have hz : 1 ≤ y⁻¹ := one_le_inv₀ hy0 |>.mpr hy'.2
      nlinarith [Real.log_le_sub_one_of_pos hy0,mul_inv_cancel₀ hy0.ne',
        mul_nonneg (sub_nonneg.mpr (hax.trans hy'.1)) (sub_nonneg.mpr hz)]
  rw [h1] at hf
  exact sub_nonneg.mp hf

lemma branch_tangent {m s d : ℝ} (hm : 0 < m) (hd : 0 ≤ d) (h1 : d ≤ 2 * m)
    (h2 : d ≤ 2 * s) :
    (2*m+d) * (s/m - 1) ≤ (2*s+d) * (log s - log m) := by
  rcases eq_or_lt_of_le (show 0 ≤ s by linarith) with e | hs
  · subst s
    have he : d = 0 := by linarith
    simp [he,hm.le]
  · rw [← Real.log_div hs.ne' hm.ne']
    have e := log_tangent_aux (div_pos hs hm) ((div_le_one (by positivity : 0 < 2*m)).mpr h1)
       (show d / (2*m) ≤ s/m by field_simp; linarith)
    convert mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2 * m) using 1 <;>
      field_simp

end Bulk.Wire

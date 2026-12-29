module

public import Bulk.SpreadSeed

/-! # A summable error over all scales -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spread

open MeasureTheory Finset Classical Metric
open scoped ENNReal
open FieldBound Local

variable {n m : ℕ} {A L r d M : ℝ} {v : Space → ℝ≥0∞}

def factor (b : ℝ) := 512 - 400/b

lemma factor_bound {b : ℝ} (hb : 0 < b) : factor b ≤ 512 :=
  sub_le_self _ (by positivity)

lemma next_factor {b : ℝ} (hb : 1 ≤ b) (hc : A*r^2*b^2 ≤ 1) :
    (1+1/(8*b))*factor b + (1+8*b)*A*(2*r)^2 ≤ factor (2*b) := by
  have hb0 := one_pos.trans_le hb
  have h1 := mul_le_mul_of_nonneg_left (factor_bound hb0) (by positivity : 0 ≤ 1/(8*b))
  have h2 : (1+8*b)*A*(2*r)^2 ≤ 36/b := by
    apply (mul_le_mul_iff_left₀ (show 0 < b^2 by positivity)).mp
    rw [show (1+8*b)*A*(2*r)^2*b^2 = 4*(1+8*b)*(A*r^2*b^2) by ring,
        show (36/b)*b^2 = 36*b by field_simp]
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans (by linarith)
  rw [add_mul,one_mul]
  refine (add_le_add (add_le_add le_rfl h1) h2).trans ?_
  unfold factor
  field_simp
  linarith

end Bulk.Spread

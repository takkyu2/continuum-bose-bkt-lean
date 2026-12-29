module

public import Bulk.DenseCore

/-! # Canonical particle costs in the original units -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

variable {a b x y : ℝ}

lemma take_log (hT : 0 < T) (hx : 0 < x) (hy : 0 < y)
    (h₁ : x ≤ Real.exp (-a/T) * y) (h₂ : y ≤ Real.exp (b/T) * x) :
    a ≤ -T * Real.log x + T * Real.log y ∧ -T * Real.log x + T * Real.log y ≤ b := by
  have ht := Real.log_le_log hx h₁
  have ht' := Real.log_le_log hy h₂
  rw [Real.log_mul (Real.exp_pos _).ne' hy.ne',Real.log_exp] at ht
  rw [Real.log_mul (Real.exp_pos _).ne' hx.ne',Real.log_exp] at ht'
  field_simp at ht ht'
  constructor <;> linarith

lemma count_change {i : ℕ} (ha : 0 < H) (hx : 0 < x) (hy : 0 < y)
    (hb : b = √(x*y)) (h : H/(x*√x) ≤ i * √y) :
    H*(y/b^3) ≤ i := by
  have hx0 := Real.sqrt_pos.mpr hx
  have hy0 := Real.sqrt_pos.mpr hy
  rw [hb,Real.sqrt_mul hx.le,mul_pow,pow_succ (√x) 2,pow_succ (√y) 2,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
  field_simp at h ⊢
  linarith

end Bulk.Dense

module

public import Bulk.DenseCore

/-! # Paying for the last few particles using insertion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

variable {c δ x t : ℝ} {i : ℕ}

lemma pay (h : 0 < t) (hc : 0 < c) (hd : 0 < δ) (hdc : δ ≤ c/4)
    (hi : (i:ℝ) ≤ x) (hx : x ≤ (1+δ)*i) (hr : ρ ≤ i)
    (hn : x ≤ n) {f : ℕ → ℝ} (hf : 0 ≤ f (n-i))
    (h1 : f n ≤ Real.exp (-c*t*x) * f (n-⌊x⌋₊))
    (h2 : ∀ j ≤ n-i, f (n-i-j) ≤ Real.exp (t*j + δ*t*ρ) * f (n-i)) :
    f n ≤ Real.exp (-(c/2)*t*i) * f (n-i) := by
  have hx0 := (Nat.cast_nonneg i).trans hi
  have hxi := Nat.le_floor hi
  have hxn := Nat.floor_le hx0
  have hxn' : ⌊x⌋₊ ≤ n := Nat.cast_le.mp (hxn.trans hn)
  have he := h2 (⌊x⌋₊ - i) (by omega)
  rw [show n-i-(⌊x⌋₊ - i) = n-⌊x⌋₊ by omega] at he
  refine (h1.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)).trans ?_
  rw [← mul_assoc,← Real.exp_add,Nat.cast_sub hxi]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hf
  have hb : -c*x + ((⌊x⌋₊:ℝ)-i) + δ*ρ ≤ -(c/2)*i := by
    linarith only [mul_le_mul_of_nonneg_left hi hc.le,hxn,hx,
      mul_le_mul_of_nonneg_left hr hd.le,mul_le_mul_of_nonneg_right hdc (Nat.cast_nonneg (α:=ℝ) i)]
  linarith only [mul_le_mul_of_nonneg_left hb h.le]

end Bulk.Dense

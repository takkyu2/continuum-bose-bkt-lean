module

public import Bulk.RivuletCompare
public import Bulk.CurrentLaplace

/-! # Two slopes for the weight on particle number -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Basin
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet Current
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {f : Space → ℝ} {o p : Space} {L T s t h a b c d ε R x y z : ℝ}
    {n j k m i q N : ℕ} {U V K M : ℝ≥0∞} {Z Y : ℕ → ℝ≥0∞}

def fac (x : ℝ) := ENNReal.ofReal (Real.exp x)

lemma fac_mul (x y : ℝ) : fac x * fac y = fac (x+y) := by
  rw [fac,fac,fac,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma fac_pos (x : ℝ) : 0 < fac x := ENNReal.ofReal_pos.mpr (Real.exp_pos _)

lemma fac_fin (x : ℝ) : fac x ≠ ∞ := ENNReal.ofReal_ne_top

@[simp] lemma fac_zero : fac 0 = 1 := by simp [fac]

@[simp] lemma fac_le : fac x ≤ fac y ↔ x ≤ y := by
  rw [fac,fac,ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,Real.exp_le_exp]

lemma fac_shift : U ≤ fac x * V ↔ fac (-x)*U ≤ V := by
  conv_lhs => rw [← ENNReal.mul_le_mul_iff_right (fac_pos (-x)).ne' (fac_fin (-x)),
    ← mul_assoc,fac_mul,neg_add_cancel,fac_zero,one_mul]

def price (x a : ℝ) (N j : ℕ) := min (x*(j-(N:ℝ))) (8*a*(j-(N:ℝ)))

lemma before (hx : 8*a ≤ x) (hj : j ≤ N) : price x a N j = x*(j-(N:ℝ)) :=
  min_eq_left (mul_le_mul_of_nonpos_right hx (sub_nonpos.mpr (Nat.cast_le.mpr hj)))

lemma after (hx : 8*a ≤ x) (hj : N ≤ j) : price x a N j = 8*a*(j-(N:ℝ)) :=
  min_eq_right (mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr (Nat.cast_le.mpr hj)))

lemma slopes (hx : 8*a ≤ x) (hj : j ≤ n) (N : ℕ) :
    8*a*(n-(j:ℝ)) ≤ price x a N n-price x a N j ∧
    price x a N n-price x a N j ≤ x*(n-(j:ℝ)) := by
  have hh := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr (show (j:ℝ) ≤ n by exact_mod_cast hj))
  rcases le_total n N with hn|hn
  · rw [before hx hn,before hx (hj.trans hn)]
    constructor <;> linarith
  rcases le_total N j with h|h
  · rw [after hx hn,after hx h]
    constructor <;> linarith
  have h₁ := before hx h
  have h₂ := after hx hn
  have h₃ : price x a N j ≤ 8*a*(j-(N:ℝ)) := min_le_right _ _
  have h₄ : price x a N n ≤ x*(n-(N:ℝ)) := min_le_left _ _
  constructor <;> linarith

end Bulk.Basin

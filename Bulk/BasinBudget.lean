module

public import Bulk.BasinPrice

/-! # Absorbing the error terms of the local insertion inequality -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Basin
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet Current
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {f : Space → ℝ} {o p : Space} {L T s t h a b c d ε R x y z : ℝ}
    {n j k m i q N : ℕ} {U V K M : ℝ≥0∞} {Z Y : ℕ → ℝ≥0∞}

variable {H A B D E X Y₀ : ℝ≥0∞}

lemma absorb (hU : U ≠ ∞) (hA : A ≠ 0) (hA' : A ≠ ∞)
    (hE : E ≠ ∞) (hD : D ≠ ∞) (hB : B ≠ ∞)
    (hcost : A*(X+E) + B*D ≤ H)
    (h : H * U ≤ A*(Y₀+E*U) + B*(D*U)) :
    X*U ≤ Y₀ := by
  have hh := le_trans (mul_le_mul_left hcost U) h
  rw [mul_add A X,add_mul,add_mul,mul_assoc A X,mul_assoc A E,mul_assoc B D,mul_add A Y₀] at hh
  have h₁ := (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top hB (ENNReal.mul_ne_top hD hU))).mp hh
  have h₂ := (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top hA' (ENNReal.mul_ne_top hE hU))).mp h₁
  exact (ENNReal.mul_le_mul_iff_right hA hA').mp h₂

lemma budget {r D C u : ℝ} (hr : 0 < r) (hb : 0 < b) (hD : 0 < D)
    (hC : 0 < C) (hu : 0 < u) (he : 0 < ε)
    (h₁ : D*(u+ε*C) ≤ 1/2) (h₂ : B*U ≤ ENNReal.ofReal (b/2)) :
    ENNReal.ofReal (D*b/r) * (ENNReal.ofReal (u*r) + ENNReal.ofReal ε * ENNReal.ofReal (C*r)) +
      B*U ≤ ENNReal.ofReal b := by
  refine le_trans (add_le_add ?_ h₂) (le_of_eq (show ENNReal.ofReal (b/2) +
      ENNReal.ofReal (b/2) = ENNReal.ofReal b by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]))
  rw [← ENNReal.ofReal_mul he.le,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show D*b/r*(u*r+ε*(C*r)) = D*(u+ε*C)*b by field_simp]
  linarith [mul_le_mul_of_nonneg_right h₁ hb.le]

end Bulk.Basin

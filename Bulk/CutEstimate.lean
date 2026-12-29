module

public import Bulk.HalfWeighted

/-! # A common finite exchange estimate before inserting the heat kernels -/

@[expose] public section
noncomputable section

open Equiv Finset
open scoped ENNReal
namespace Bulk.Half

variable {n : ℕ}

/-- The weights here are arbitrary positive weights on permutations of the labels. -/
structure Estimate (F : Perm (Fin (n+1)) → ℝ) (k : ℕ) (a : ℝ) : Prop where
  nonneg : ∀ π, 0 ≤ F π
  lower : 0 ≤ a
  bound : ∀ {V : Type} [Fintype V] [DecidableEq V] (v : Fin (n+1) → V)
    (w : Perm (Fin (n+1)) → ℝ≥0∞) (D : Fin (n+1) → Perm (Fin (n+1)) → ℝ≥0∞),
    (∀ i π, w π ≤ D i π) →
    (∀ i j, v i = v j → i ≠ j → ∀ π, 4 * w π ≤ w (π * swap i j) + 2 * D i π + D j π) →
    k * (∑ π, ENNReal.ofReal (F π) * w π) + 3 * ((n+1:ℕ):ℝ≥0∞) * (∑ π, w π) ≤
      (ENNReal.ofReal a + Fintype.card V) * (∑ π, w π) + 3 * ∑ i, ∑ π, D i π

lemma pair_estimate (n : ℕ) : Estimate (n:=n) fraction (2*n) ((n+1:ℕ):ℝ) := by
  refine ⟨fraction_nn,by positivity,?_⟩
  intro V _ _ v w D hd he
  have h := weighted v w D hd he
  rw [Fintype.card_fin] at h
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc 2,ENNReal.ofReal_natCast]
  exact (add_le_add (mul_le_mul_right (sample_total v w) _) le_rfl).trans h

end Bulk.Half

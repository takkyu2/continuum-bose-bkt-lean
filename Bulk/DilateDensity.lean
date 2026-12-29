module

public import Bulk.DilatePartition

/-! # Scaling with one particle pinned at two distinct points -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dilate

open MeasureTheory Module Set
open scoped ENNReal Pointwise

variable {b L t T ρ : ℝ} {n : ℕ} {v w : Space → ℝ≥0∞}

theorem pin (b : ℝ) (x : Space) (X : Fin n → Space) :
    (Fin.cons (b • x) (b • X) : Fin (n+1) → Space) =
      b • (Fin.cons x X : Fin (n+1) → Space) := by
  funext i
  cases i using Fin.cases <;> simp

lemma two_ends (hb : 0 < b) (hv : IsRepulsive v) (hw : IsRepulsive w)
    (h : related b v w) (hL : 0 < L) (hT : 0 < T) (x y : Space) (π : Perm (Fin (n+1))) :
    (∫ X in {X : Fin n → Space | ∀ i, X i ∈ cell (b*L)},
      gibbsKernel w (b*L) (1/(T/b^2)) 0 (Fin.cons (b • x) X : Fin (n+1) → Space)
        ((Fin.cons (b • y) X : Fin (n+1) → Space) ∘ π)) =
      (b^3)⁻¹ • (∫ X in {X : Fin n → Space | ∀ i, X i ∈ cell L},
        gibbsKernel v L (1/T) 0 (Fin.cons x X : Fin (n+1) → Space)
          ((Fin.cons y X : Fin (n+1) → Space) ∘ π)) := by
  have he (X : Fin n → Space) :
      (Fin.cons (b • y) (b • X) : Fin (n+1) → Space) ∘ π =
        b • ((Fin.cons y X : Fin (n+1) → Space) ∘ π) := by rw [pin];rfl
  rw [integral_cells hb]
  simp_rw [he,pin,at_zero hb hv hw h hL hT]
  rw [integral_smul,smul_smul,show b^(3*n) * (b^(3*(n+1)))⁻¹ = (b^3)⁻¹ by
    rw [Nat.mul_add,Nat.mul_one,pow_add];field_simp]

theorem density (hb : 0 < b) (hv : IsRepulsive v) (hw : IsRepulsive w)
    (h : related b v w) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x y : Space) :
    densityMatrix w (b*L) (T/b^2) n (b • x) (b • y) =
      (b^3)⁻¹ • densityMatrix v L T n x y := by
  unfold densityMatrix
  rw [partition hb hv hw h hL hT]
  simp_rw [two_ends hb hv hw h hL hT]
  rw [← Finset.smul_sum,Complex.real_smul,Complex.real_smul]
  ring

end Bulk.Dilate

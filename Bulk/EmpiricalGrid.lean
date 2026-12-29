module

public import Bulk.EmpiricalCount
public import Bulk.EmpiricalSector

/-! # Remove a size-biased cycle with a test function on the remaining count -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Empirical

open Finset Filter Topology Fugacity Tag
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T D x z a b c ε : ℝ} {n m j k i : ℕ}

def pay (k : ℕ) (f : ℝ → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (π : Perm ι) :=
  count k π * f (count k π)

def nextPay (k : ℕ) (f : ℝ → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (π : Perm ι) :=
  f (k + count k π)

lemma grid (hv : IsRepulsive v) (hL : 1 ≤ L) (hD : 0 < D)
    (hi : i ≤ n) (hn : ((n-i:ℕ):ℝ) ≤ D * L^3)
    {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (m j : ℕ) :
    ENNReal.ofReal (L ^ 3 * corrected D (strength v) (i+1)) *
      Tag.z v L 1 m j (n:=n-i) (nextPay (i+1) f) ≤
        Tag.z v L 1 m j (n:=n+1) (pay (i+1) f) ∧
    Tag.z v L 1 m j (n:=n+1) (pay (i+1) f) ≤
      ENNReal.ofReal (L ^ 3 * torus L (i+1)) *
        Tag.z v L 1 m j (n:=n-i) (nextPay (i+1) f) := by
  have he : Tag.z v L 1 m j (n:=n+1) (pay (i+1) f) = ((n-i)! : ℝ≥0∞)⁻¹ *
      ∑ σ : Perm (Fin (n-i)), ENNReal.ofReal (nextPay (i+1) f σ) *
        factor v L m j (sumCongr (finRotate (i+1)) σ) := by
    unfold Tag.z pay
    simp_rw [ENNReal.ofReal_mul (count_nn _ _)]
    exact count_sort _ _ _ hi (fun t => ENNReal.ofReal (f t))
  rw [he]
  unfold Tag.z
  rw [mul_left_comm _ ((n-i)! : ℝ≥0∞)⁻¹,mul_left_comm (ENNReal.ofReal (L^3*torus L (i+1)))
    ((n-i)! : ℝ≥0∞)⁻¹]
  have hu := fun σ : Perm (Fin (n-i)) => sandwich hv hL hD m j (n-i) (i+1) σ (Nat.succ_pos i) hn
  constructor
  · refine mul_le_mul_right ?_ _
    rw [Finset.mul_sum]
    refine sum_le_sum fun σ _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (hu σ).1 _
  · refine mul_le_mul_right ?_ _
    rw [Finset.mul_sum]
    refine sum_le_sum fun σ _ => ?_
    rw [mul_left_comm (ENNReal.ofReal (L^3*torus L (i+1)))]
    exact mul_le_mul_right (hu σ).2 _

end Bulk.Empirical

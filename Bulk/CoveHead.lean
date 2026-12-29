module

public import Bulk.CoveEdge

/-! # Keeping the interaction of the first two particles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

open Half

def duo {S : Type} (x y : S) : Vec S 2 := put x (put y Fin.elim0)

lemma duo_ext {S : Type} (X : Vec S 2) : duo (X 0) (X (Fin.succ 0)) = X := by
  funext i; fin_cases i <;> rfl

lemma split_energy (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (x y : Space) (X : Vec Space n) :
    energy v L m (duo x y) + energy v L m X ≤ energy v L m (put x (put y X)) := by
  unfold energy
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hz {k : ℕ} (i : Fin k) : (0 : Fin (k+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  simp only [hz,duo, Fin.sum_univ_succ,put_zero,put_succ,Fin.succ_ne_zero,Ne.symm,
     Fin.succ_inj,Finset.univ_eq_empty,Finset.sum_empty,↓reduceIte,add_zero,zero_add,sum_add_distrib]
  rw [add_assoc]
  refine add_le_add (le_add_of_nonneg_right (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)) ?_
  exact add_le_add (le_add_of_nonneg_right (sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
    (le_add_of_nonneg_of_le (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (le_add_of_nonneg_left (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)))

lemma split_free (hh : 0 < s) (x y a b : Space) (X Y : Vec Space n) :
    ENNReal.ofReal (freeKernel s (put x (put y X)) (put a (put b Y))) =
      ENNReal.ofReal (freeKernel s (duo x y) (duo a b)) * ENNReal.ofReal (freeKernel s X Y) := by
  simp only [duo,Unfold.ofReal_freeKernel hh, Fin.prod_univ_succ,put_zero,put_succ,
    univ_eq_empty,prod_empty,mul_one,mul_assoc]

end Bulk.Cove

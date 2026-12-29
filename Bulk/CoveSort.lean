module

public import Bulk.CoveEdge

/-! # The outgoing choice is uniform among the unmarked labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Half
open scoped ENNReal Nat
variable {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν] {n : ℕ}

def endAt (F : TraceFn S n) (y : S) (p : Fin (n+1)) (X : Vec S n) :=
  sumEnd F X (put y X p) (drop (put y X ∘ swap 0 p))

def terms (F : TraceFn S n) (y : S) (X : Vec S n) :=
  ∑ π : Perm (Fin (n+1)), F X (put y X (π 0)) (drop (put y X ∘ π))

lemma sort (F : TraceFn S n) (y : S) (X : Vec S n) :
    terms F y X = ∑ p, endAt F y p X := by
  rw [terms,← Equiv.sum_comp Perm.decomposeFin.symm,Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun π _ => ?_
  have he : drop (put y X ∘ Perm.decomposeFin.symm (p,π)) =
      drop (put y X ∘ swap 0 p) ∘ π := by funext i; simp [drop]
  rw [he,Perm.decomposeFin_symm_apply_zero]

lemma jump (y : S) (X : Vec S n) (i : Fin n) :
    drop (put y X ∘ swap 0 i.succ) = Function.update X i y := by
  funext j
  by_cases h : j = i
  · subst j; simp [drop]
  simp [drop,h,swap_apply_of_ne_of_ne]

lemma change (i : Fin (n+1)) (y : S) (X : Vec S (n+1)) :
    Function.update (X ∘ swap 0 i) i y = Function.update X 0 y ∘ swap 0 i := by
  funext j
  by_cases h : j = i
  · simp [h]
  have hj : swap (0 : Fin (n+1)) i j ≠ 0 := by
    intro he
    exact h ((swap 0 i).injective (he.trans (swap_apply_right _ _).symm))
  simp [h,hj]

lemma relabel {F : TraceFn S (n+1)} (h : stable F) (y : S) (i : Fin (n+1))
    (X : Vec S (n+1)) :
    endAt F y i.succ (X ∘ swap 0 i) = endAt F y (0 : Fin (n+1)).succ X := by
  rw [endAt,endAt,jump,jump,change,put_succ,put_succ, Function.comp_apply,swap_apply_right,
    symmetric h]

end Bulk.Cove

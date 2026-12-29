module

public import Bulk.SailTail

/-! # The probability of prescribed bits without the zero-bit constraints -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Deck
open Finset Wire Sail Classical
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t j : ℕ}
    {π τ : Perm ι} {i l : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}

lemma bit (i : ι) (α : ℝ) (hw : UnitLaw (markWeight α (ι:=ι))) :
    chance (markWeight α) (fun U => i ∈ U) = α := by
  have he (U : Finset ι) : mark (∀ j ∈ ({i} : Finset ι), j ∉ U) = 1-mark (i ∈ U) := by
    rw [← mark_not];simp
  have h := no_bit α ({i} : Finset ι)
  rw [chance] at h
  simp only [he,card_singleton,pow_one,avg_sub,hw.const] at h
  unfold chance
  linarith

lemma prescribed (hw : UnitLaw (markWeight α (ι:=ι))) (D : Finset ι) :
    chance (markWeight α) (fun U => D ⊆ U) = α^D.card := by
  induction D using Finset.induction_on with
  | empty => simpa [chance] using hw.const 1
  | @insert i D hi ih =>
    have he (U : Finset ι) : mark (insert i D ⊆ U) = mark (i ∈ U) * mark (D ⊆ U) := by
      rw [insert_subset_iff,mark_and]
    have h₁ : Reads {i} (fun U => mark (i ∈ U)) :=
      fun _ _ h => congrArg mark (propext (h i (mem_singleton_self i)))
    have h₂ : Reads D (fun U => mark (D ⊆ U)) := by
      intro V W h
      exact congrArg mark (propext ⟨fun hs j hj => (h j hj).mp (hs hj),
        fun hs j hj => (h j hj).mpr (hs hj)⟩)
    rw [chance]
    simp only [he]
    rw [independent hw h₁ h₂ (disjoint_singleton_left.mpr hi),card_insert_of_notMem hi,pow_succ']
    exact congrArg₂ (· * ·) (bit i α hw) ih

lemma all_chosen (hw : UnitLaw (markWeight α (ι:=ι))) (f : Fin r ↪ ι) :
    chance (markWeight α) (fun U => ∀ i, f i ∈ U) = α^r := by
  simpa [Finset.subset_iff] using prescribed hw (univ.map f)

end Bulk.Deck

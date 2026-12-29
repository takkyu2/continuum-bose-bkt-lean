module

public import Bulk.WireEntropy

/-! # The event of avoiding a set of pins and the total returned color -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical

def returned (P T : Finset ι) (π : Perm ι) := ∑ j ∈ T, ink π P T j

def avoid (E T : Finset ι) (π : Perm ι) : ℝ := if Disjoint T (active π E) then 1 else 0

variable {E T P : Finset ι} {π : Perm ι} {j : ι}

omit [Fintype ι] [DecidableEq ι] in
lemma returned_full (P : Finset ι) :
    returned P T π = T.card ↔ (∀ j ∈ T, ink π P T j = 1) := by
  have hh := Finset.sum_eq_sum_iff_of_le
    (s := T) (f := ink π P T) (g := fun _ => (1:ℝ)) (fun j _ => (ink_mem _ _ _ j).2)
  simpa [returned] using hh

lemma returned_split (hd : Disjoint E T) (π : Perm ι) :
    (∀ j ∈ T, ink π (E ∪ T) T j = 1) ↔ ∀ j ∈ E, ink π (E ∪ T) T j = 0 := by
  have e := ink_sum π (show T ⊆ E ∪ T from Finset.subset_union_right)
  rw [Finset.sum_union hd] at e
  rw [← returned_full,← Finset.sum_eq_zero_iff_of_nonneg
    (s := E) (f := ink π (E ∪ T) T) (fun j _ => (ink_mem _ _ _ _).1)]
  unfold returned
  constructor <;> intro h <;> linarith

lemma Red.from_selected (h : Red π P T j) : j ∈ Wire.active π T := by
  induction h with
  | start i hi => exact (stable_active _ _ _).mpr (pins_active π T hi)
  | pass _ _ _ ih => exact (stable_active _ _ _).mpr ih

lemma avoid_success (hd : Disjoint E T) (π : Perm ι) :
    Disjoint T (active π E) ↔ ∀ j ∈ T, ink π (E ∪ T) T j = 1 := by
  constructor
  · intro h
    rw [returned_split hd]
    intro j hj
    refine ite_eq_right fun hr => ?_
    obtain ⟨t,ht,he⟩ := mem_active.mp (Red.from_selected hr)
    exact Finset.disjoint_left.mp h ht (mem_active.mpr ⟨j,hj,he.symm⟩)
  · intro h
    have e := (returned_split hd π).mp h
    have hs (i : ι) : ink π (E ∪ T) T (π i) = ink π (E ∪ T) T i := by
      rw [ink_step π (show T ⊆ E ∪ T from Finset.subset_union_right)]
      by_cases ht : i ∈ T
      · simp [ht,h i ht]
      · by_cases he : i ∈ E
        · simp [ht,he,e i he]
        · simp [ht,he]
    refine Finset.disjoint_left.mpr fun i hi h1 => ?_
    obtain ⟨j,hj,he⟩ := mem_active.mp h1
    have hh := propagate he (p := fun k => ink π (E ∪ T) T k = 1)
      (h i hi) (fun k hk => (hs k).trans hk)
    exact zero_ne_one ((e j hj).symm.trans hh)

lemma avoid_eq (hd : Disjoint E T) : avoid E T = success (E ∪ T) T := by
  ext π
  have h := avoid_success hd π
  unfold avoid success
  split_ifs <;> grind

end Bulk.Wire

module

public import Bulk.SailSpan

/-! # The support of each test and exclusion on overlapping supports -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sail
open Finset Wire Classical
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t : ℕ}
    {π τ σ : Perm ι} {i l j : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}

def trail (π : Perm ι) (k : ℕ) (i : ι) :=
  (range k).image (fun r => path π i (r+1))

def arc (π : Perm ι) (k : ℕ) (i : ι) := insert i (trail π k i)

lemma on_trail : j ∈ trail π k i ↔ ∃ r : ℕ, 0 < r ∧ r ≤ k ∧ path π i r = j := by
  simp only [trail,mem_image,mem_range]
  constructor
  · rintro ⟨r,hr,h⟩
    exact ⟨_,by omega,by omega,h⟩
  rintro ⟨_|r,hr,hk,rfl⟩
  · omega
  exact ⟨r,hk,rfl⟩

lemma on_arc : j ∈ arc π k i ↔ Window π k i j := by
  rw [arc,mem_insert,on_trail]
  constructor
  · rintro (rfl|⟨r,_,h,h'⟩)
    · exact ⟨0,Nat.zero_le _,zero _ _⟩
    exact ⟨r,h,h'⟩
  rintro ⟨_|r,hr,rfl⟩
  · exact Or.inl (zero _ _)
  exact Or.inr ⟨r+1,by omega,hr,rfl⟩

lemma test : Start π k U i ↔ i ∈ U ∧ ∀ l ∈ trail π k i, l ∉ U := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro l hl
    obtain ⟨r,hr,hk,rfl⟩ := on_trail.mp hl
    exact h.2 _ hr hk
  rintro ⟨h,ht⟩
  exact ⟨h,fun r hr hk => ht _ (on_trail.mpr ⟨r,hr,hk,rfl⟩)⟩

lemma test_read (π : Perm ι) (k : ℕ) (i : ι) :
    ∀ U V, (∀ j ∈ arc π k i, j ∈ U ↔ j ∈ V) → (Start π k U i ↔ Start π k V i) := by
  intro U V h
  simp only [test,h i (mem_insert_self i (trail π k i))]
  exact and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun hj =>
    not_congr (h _ (mem_insert_of_mem hj)))

lemma exclusion (hi : Start π k U i) (hj : Start π k U j) (he : i ≠ j) :
    Disjoint (arc π k i) (arc π k j) := by
  refine Finset.disjoint_left.mpr fun l h h' => ?_
  obtain ⟨r,hr,hr'⟩ := on_arc.mp h
  obtain ⟨s,hs,hs'⟩ := on_arc.mp h'
  exact he (distinct hi hj hr hs (hr'.trans hs'.symm)).1

end Bulk.Sail

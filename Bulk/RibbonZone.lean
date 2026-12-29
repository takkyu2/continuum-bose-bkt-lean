module

public import Bulk.RibbonFlip
public import Bulk.RibbonPad

/-! # The interiors and sources of entire families of disjoint paths -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

variable {ι : Type} [DecidableEq ι] {π : Perm ι} {k : ℕ} {A B P : Finset ι}
  {e : ι × ι} {i j : ι}

def middle (π : Perm ι) (k : ℕ) (A : Finset ι) := A.biUnion (arc π k)
def zone (π : Perm ι) (k : ℕ) (A : Finset ι) := A.biUnion (sources π k)
def turn (π : Perm ι) (e : ι × ι) := π * swap e.1 e.2

@[simp] lemma turn_twice (π : Perm ι) (e : ι × ι) : turn (turn π e) e = π := by
  simp [turn,mul_assoc]

lemma ends_sub : ends e ⊆ A ↔ e.1 ∈ A ∧ e.2 ∈ A := by simp [ends,insert_subset_iff]

lemma turn_active (h : ends e ⊆ active π P k) :
    active (turn π e) P k = active π P k :=
  flip_active (ends_sub.mp h).1 (ends_sub.mp h).2

lemma turn_fix (hi : i ∉ ends e) : turn π e i = π i := by
  simp only [ends,mem_insert,mem_singleton,not_or] at hi
  simp [turn,swap_apply_of_ne_of_ne hi.1 hi.2]

lemma middle_union (π : Perm ι) (k : ℕ) (A B : Finset ι) :
    middle π k (A ∪ B) = middle π k A ∪ middle π k B := union_biUnion

@[simp] lemma middle_empty (π : Perm ι) (k : ℕ) : middle π k ∅ = ∅ := by simp [middle]

lemma middle_sub (π : Perm ι) (k : ℕ) (h : A ⊆ B) :
    middle π k A ⊆ middle π k B := by
  intro j hj
  obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hj
  exact mem_biUnion.mpr ⟨i,h hi,hh⟩

lemma zone_eq (π : Perm ι) (k : ℕ) (A : Finset ι) :
    zone π k A = A ∪ middle π k A := by
  ext x
  simp [zone,sources,middle,exists_or, and_or_left]

lemma zone_enters (h : π i ∈ middle π k A) : i ∈ zone π k A := by
  obtain ⟨x,hx,hi⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨x,hx,enters hi⟩

lemma middle_zone (π : Perm ι) (k : ℕ) (A : Finset ι) : middle π k A ⊆ zone π k A := by
  rw [zone_eq]; exact subset_union_right

lemma sub_zone (π : Perm ι) (k : ℕ) (A : Finset ι) : A ⊆ zone π k A := by
  rw [zone_eq]; exact subset_union_left

lemma middle_P (h : A ⊆ active π P k) : Disjoint (middle π k A) P := by
  rw [disjoint_left]
  intro i hi
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hi
  exact disjoint_left.mp (active_mem.mp (h hj)).2 hj'

lemma zone_disjoint (ha : A ⊆ active π P k) (hb : B ⊆ active π P k) (h : Disjoint A B) :
    Disjoint (zone π k A) (zone π k B) := by
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨x,hx,hx'⟩ := mem_biUnion.mp hi
  obtain ⟨y,hy,hy'⟩ := mem_biUnion.mp hj
  exact disjoint_left.mp (source_disjoint (ha hx) (hb hy)
    (fun e => disjoint_left.mp h hx (e.symm ▸ hy))) hx' hy'

lemma middle_disjoint (ha : A ⊆ active π P k) (hb : B ⊆ active π P k) (h : Disjoint A B) :
    Disjoint (middle π k A) (middle π k B) :=
  (zone_disjoint ha hb h).mono (middle_zone _ _ _) (middle_zone _ _ _)

lemma middle_turn (he : ends e ⊆ active π P k) (ha : A ⊆ active π P k)
    (hs : ends e ⊆ A ∨ Disjoint (ends e) A) :
    middle (turn π e) k A = middle π k A := by
  obtain ⟨hi,hj⟩ := ends_sub.mp (he.trans (active_sub _ _ _))
  have ht (x : ι) (hx : x ∈ A) : swap e.1 e.2 x ∈ A := by
    rcases hs with hs|hs
    · exact (swapped_mem (ends_sub.mp hs).1 (ends_sub.mp hs).2).mpr hx
    have hn : x ∉ ends e := fun h => disjoint_left.mp hs h hx
    simp only [ends,mem_insert,mem_singleton,not_or] at hn
    rwa [swap_apply_of_ne_of_ne hn.1 hn.2]
  ext y
  simp only [middle,mem_biUnion]
  constructor
  · rintro ⟨i,hi',hm⟩
    exact ⟨_,ht i hi',by rwa [← flip_arc hi hj (ha (ht i hi'))]⟩
  rintro ⟨i,hi',hm⟩
  refine ⟨_,ht i hi',?_⟩
  rw [turn,flip_arc hi hj (ha (ht _ (ht _ hi'))),swap_apply_self]
  exact hm

lemma zone_turn (he : ends e ⊆ active π P k) (ha : A ⊆ active π P k)
    (hs : ends e ⊆ A ∨ Disjoint (ends e) A) :
    zone (turn π e) k A = zone π k A := by
  rw [zone_eq,zone_eq,middle_turn he ha hs]

end Bulk.Ribbon

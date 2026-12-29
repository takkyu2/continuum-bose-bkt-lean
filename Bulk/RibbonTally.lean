module

public import Bulk.RibbonZone

/-! # Reading a list of disjoint exchanges in both directions -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

variable {ι : Type} [DecidableEq ι] {π : Perm ι} {e a : ι × ι} {M : List (ι × ι)}

lemma turn_comm (π : Perm ι) (hd : Disjoint (ends e) (ends a)) :
    turn (turn π e) a = turn (turn π a) e := by
  have h {e a : ι × ι} (h : Disjoint (ends e) (ends a)) (i : ι) (hi : i ∈ ends e) :
      turn (turn π e) a i = turn (turn π a) e i := by
    rw [turn_fix (fun g => disjoint_left.mp h hi g)]
    change π (swap e.1 e.2 i) = turn π a (swap e.1 e.2 i)
    have hh : swap e.1 e.2 i ∈ ends e :=
      (swapped_mem (show e.1 ∈ ends e by simp [ends]) (show e.2 ∈ ends e by simp [ends])).mpr hi
    exact (turn_fix (fun g => disjoint_left.mp h hh g)).symm
  ext i
  by_cases he : i ∈ ends e
  · exact h hd _ he
  by_cases ha : i ∈ ends a
  · exact (h hd.symm _ ha).symm
  rw [turn_fix ha, turn_fix he, turn_fix he, turn_fix ha]

@[simp] lemma used_reverse (M : List (ι × ι)) : used M.reverse = used M := by
  ext i; simp only [used_mem,List.mem_reverse]

lemma used_append (M N : List (ι × ι)) : used (M ++ N) = used M ∪ used N := by
  induction M with
  | nil => simp
  | cons a M ih => simp [ih,union_assoc]

omit [DecidableEq ι] in
lemma reverse_sep (h : M.Pairwise separate) : M.reverse.Pairwise separate := by
  rw [List.pairwise_reverse]
  exact h.imp fun ha => separate.symm ha

def tally (F : ι × ι → Finset ι → ℝ) (R : Finset ι) : List (ι × ι) → ℝ
  | [] => 0
  | a::M => F a R + tally F (R ∪ ends a) M

lemma tally_append (F : ι × ι → Finset ι → ℝ) (R : Finset ι) (M N : List (ι × ι)) :
    tally F R (M ++ N) = tally F R M + tally F (R ∪ used M) N := by
  induction M generalizing R with
  | nil => simp [tally]
  | cons a M ih => simp [tally,ih,union_assoc,add_assoc]

lemma tally_split (F : ι × ι → Finset ι → ℝ) (h : M.Pairwise separate)
    {R T : Finset ι} (hu : Disjoint R T) (hr : Disjoint (used M) R)
    (ht : Disjoint (used M) T) (hs : ∀ a ∈ M, ∀ U V,
      U ⊆ R ∪ used M → V ⊆ T ∪ used M →
      Disjoint (ends a) U → Disjoint (ends a) V → Disjoint U V →
      F a ∅ ≤ F a U + F a V) :
    (M.map (fun a => F a ∅)).sum ≤ tally F R M + tally F T M.reverse := by
  induction M generalizing R with
  | nil => simp [tally]
  | cons a M ih =>
    rw [used_cons,disjoint_union_left] at hr ht
    have hd := used_extend h
    have h₁ := hs a (by simp) R (T ∪ used M) subset_union_left
      (union_subset_union (Subset.refl _) (by rw [used_cons]; exact subset_union_right))
      hr.1 (disjoint_union_right.mpr ⟨ht.1,hd⟩) (disjoint_union_right.mpr ⟨hu,hr.2.symm⟩)
    have h₂ := ih (List.pairwise_cons.mp h).2
      (disjoint_union_left.mpr ⟨hu,ht.1⟩) (disjoint_union_right.mpr ⟨hr.2,hd.symm⟩)
      ht.2 (fun b hb U V hb₁ hb₂ => hs b (List.mem_cons_of_mem _ hb) U V
        (by simpa [used_cons,union_assoc] using hb₁)
        (fun i hi => by
          rw [used_cons,← union_assoc]
          exact union_subset_union (show T ⊆ T ∪ ends a from subset_union_left)
            (Subset.refl _) (hb₂ hi)))
    rw [List.map_cons,List.sum_cons,List.reverse_cons,tally,tally_append,used_reverse,
      tally,tally,add_zero]
    linarith

end Bulk.Ribbon

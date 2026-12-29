module

public import Bulk.RibbonGreedy

/-! # Complete a matching with singletons, without changing a switching score -/

@[expose] public section
noncomputable section
open Equiv Finset
namespace Bulk.Ribbon
variable {ι : Type} [DecidableEq ι] {M : List (ι × ι)} {a b : ι × ι}

def ends (a : ι × ι) : Finset ι := {a.1,a.2}
def used (M : List (ι × ι)) := M.toFinset.biUnion ends

@[simp] lemma used_nil : used ([] : List (ι × ι)) = ∅ := by simp [used]
@[simp] lemma used_cons : used (a::M) = ends a ∪ used M := by simp [used]

lemma used_mem {i : ι} : i ∈ used M ↔ ∃ a ∈ M, i ∈ ends a := by
  simp [used]

lemma ends_disjoint : Disjoint (ends a) (ends b) ↔ separate a b := by
  simp [ends,separate,disjoint_left]
  grind

lemma used_extend (h : (a::M).Pairwise separate) : Disjoint (ends a) (used M) := by
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨b,hb,hb'⟩ := used_mem.mp hj
  exact disjoint_left.mp (ends_disjoint.mpr ((List.pairwise_cons.mp h).1 _ hb)) hi hb'

lemma length_used (h : M.Pairwise separate) : M.length ≤ (used M).card := by
  induction M with
  | nil => simp
  | cons a M ih =>
    rw [used_cons,card_union_of_disjoint (used_extend h),List.length_cons]
    have h₁ : 0 < (ends a).card := card_pos.mpr ⟨a.1,by simp [ends]⟩
    have h₂ := ih (List.pairwise_cons.mp h).2
    omega

lemma pad {G : ι × ι → Prop} {A : Finset ι} (F : ι × ι → ℝ)
    (hF : ∀ i, F (i,i) = 0) (hG : ∀ i ∈ A, G (i,i)) (h : M.Pairwise separate)
    (hg : ∀ a ∈ M, G a) (hs : used M ⊆ A) :
    ∃ L : List (ι × ι), L.Pairwise separate ∧ (∀ a ∈ L, G a) ∧
      used L = A ∧ (L.map F).sum = (M.map F).sum := by
  generalize he : A \ used M = S
  induction S using Finset.induction_on generalizing M with
  | empty =>
    have ha : A ⊆ used M := sdiff_eq_empty_iff_subset.mp he
    exact ⟨M,h,hg,Subset.antisymm hs ha,rfl⟩
  | @insert i S hi ih =>
    have hm : i ∈ A \ used M := by rw [he]; exact mem_insert_self _ _
    obtain ⟨ha,hu⟩ := mem_sdiff.mp hm
    have hp : ((i,i)::M).Pairwise separate := by
      refine List.pairwise_cons.mpr ⟨fun b hb => ends_disjoint.mp ?_,h⟩
      rw [disjoint_left]
      intro x hx hy
      have hx' : x = i := by simpa [ends] using hx
      exact hu (hx' ▸ used_mem.mpr ⟨b,hb,hy⟩)
    have hh : ∀ b ∈ ((i,i)::M), G b := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact hG i ha
      exact hg b hb
    have h₀ : used ((i,i)::M) ⊆ A := by simpa [ends] using insert_subset ha hs
    have h₁ : A \ used ((i,i)::M) = S := by
      have h₁ : A \ used ((i,i)::M) = (A \ used M).erase i := by
        ext x; simp [ends]; tauto
      rw [h₁,he,erase_insert hi]
    obtain ⟨L,hl,hl',hs',he'⟩ := ih hp hh h₀ h₁
    exact ⟨L,hl,hl',hs',by simpa [hF] using he'⟩

end Bulk.Ribbon

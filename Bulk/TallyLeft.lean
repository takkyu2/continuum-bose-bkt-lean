module

public import Bulk.TallyPairs

/-! # Projecting the selected left half of each doubled cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tally
open Block Wire Route Classical Sum
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ} {π α β : Perm ι}
    {W T : Finset ι} {X : ι → Point} {c : ι → Paint}


omit [DecidableEq ι] in
lemma collapse_left (π α β : Perm ι) (i : ι ⊕ ι) (c : ι → Paint)
    (R : Finset (ι ⊕ ι)) (hr : ∀ k ∈ R, ∃ u, k = inl u ∧ c u ≠ none) :
    Net.count (doubled π α β) R i ≤ score (painted (c ∘ α)) (β * π * α) := by
  let f := fun k => hit (β * π * α) (project α i) k
  have h (k : ι ⊕ ι) : hit (doubled π α β) i k ≤ f (project α k) := by
    by_cases he : (doubled π α β).SameCycle i k
    · simp [hit,f,he,collapse he]
    rw [hit,mark_false he];exact mark_nn _
  have hi : Set.InjOn (project α) R := by
    intro x hx y hy he
    obtain ⟨u,rfl,_⟩ := hr x hx
    obtain ⟨v,rfl,_⟩ := hr y hy
    exact congrArg inl (α.symm.injective he)
  have ht : R.image (project α) ⊆ painted (c ∘ α) := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨u,rfl,hu⟩ := hr k hk
    simp [painted,project,hu]
  refine (Finset.sum_le_sum fun k _ => h k).trans ?_
  rw [← Finset.sum_image hi]
  exact (Net.count_mono _ ht _).trans (count_le_score ..)

end Bulk.Tally

module

public import Bulk.DeckPlot

/-! # An ordered witness for every permutation of r selected starts -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Deck
open Finset Wire Sail Classical
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t j : ℕ}
    {π τ : Perm ι} {i l : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}

variable {A : ι → ι → Prop}

lemma sample (h : r ≤ (counted π k A U).card) :
    ∃ f : Fin r ↪ ι, ∀ i, Start π k U (f i) ∧ A (f i) (path π (f i) k) := by
  obtain ⟨g⟩ : Nonempty (Fin r ↪ ↥(counted π k A U)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨⟨fun i => g i,fun _ _ he => g.injective (Subtype.ext he)⟩,fun i => ?_⟩
  obtain ⟨he,ha⟩ := mem_filter.mp (g i).property
  exact ⟨mem_starts.mp he,ha⟩

def Allows (π : Perm ι) (A : ι → ι → Prop) (U : Finset ι) (e : Map ι k r) :=
  Valid π A e ∧ ∀ i, first e i ∈ U

lemma permutations (h : r ≤ (counted π k A U).card) :
    ∃ g : Perm (Fin r) ↪ Map ι k r, ∀ σ, Allows π A U (g σ) := by
  obtain ⟨f,hf⟩ := sample h
  let F (σ : Perm (Fin r)) := σ.toEmbedding.trans f
  have hs (σ : Perm (Fin r)) (i) : Start π k U (F σ i) := (hf (σ i)).1
  let g (σ : Perm (Fin r)) := lay (F σ) (hs σ)
  have he (σ : Perm (Fin r)) (i) : first (g σ) i = f (σ i) := lay_first _ _ _
  have hu : Function.Injective g := by
    intro σ τ hh
    apply Equiv.ext
    intro i
    apply f.injective
    rw [← he,← he,hh]
  refine ⟨⟨g,hu⟩,fun σ => ?_⟩
  have hv : Follows (g σ) π := lay_follows _ _
  change Allows π A U (g σ)
  refine ⟨⟨hv,fun i => ?_⟩,fun i => ?_⟩
  · rw [last_path hv,he]
    exact (hf _).2
  rw [he]
  exact (hf _).1.1

lemma unordered (π : Perm ι) (k r : ℕ) (A : ι → ι → Prop) (U : Finset ι) :
    (r ! : ℝ) * mark (r ≤ (counted π k A U).card) ≤
      ∑ e : Map ι k r, mark (Allows π A U e) := by
  by_cases h : r ≤ (counted π k A U).card
  · obtain ⟨g,hg⟩ := permutations h
    have ht := sum_le_sum_of_subset_of_nonneg (f:=fun e => mark (Allows π A U e))
      (subset_univ (univ.map g)) (fun _ _ _ => mark_nn _)
    rw [sum_map] at ht
    simpa only [mark_true h,mul_one,mark_true (hg _),sum_const,card_univ,Fintype.card_perm,
      Fintype.card_fin,nsmul_eq_mul] using ht
  rw [mark_false h,mul_zero]
  exact sum_nonneg fun _ _ => mark_nn _

end Bulk.Deck

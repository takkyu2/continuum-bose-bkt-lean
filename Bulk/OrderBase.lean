module

public import Bulk.EwensFinite

/-! # Decreasing rearrangements by finite superlevel sets -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

/-- The descending sequence, indexed from zero and padded by zeroes. -/
def rank {ι : Type} (w : ι → ℝ) (j : ℕ) := sSup (insert 0 {x : ℝ |
  ∃ S : Finset ι, j < S.card ∧ ∀ i ∈ S, x ≤ w i})

variable {w f g : ι → ℝ} {S : Finset ι}

lemma rank_le (hx : 0 ≤ x)
    (h : ∀ b : ℝ, 0 < b → ∀ S : Finset ι, j < S.card → (∀ i ∈ S, b ≤ w i) → b ≤ x) :
    rank w j ≤ x := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro b (hb|⟨S,hS,hb⟩)
  · exact hb.le.trans hx
  rcases le_or_gt b 0 with h'|h'
  · exact h'.trans hx
  exact h b h' S hS hb

lemma rank_bdd (h : ∀ i, w i ≤ x) (j : ℕ) :
    BddAbove (insert 0 {b : ℝ | ∃ S : Finset ι, j < S.card ∧ ∀ i ∈ S, b ≤ w i}) := by
  refine ⟨max 0 x,?_⟩
  rintro b (hb|⟨S,hS,hb⟩)
  · exact hb.le.trans (le_max_left _ _)
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_le j |>.trans_lt hS)
  exact (hb i hi).trans ((h i).trans (le_max_right _ _))

lemma rank_nn (h : ∀ i, w i ≤ x) (j : ℕ) : 0 ≤ rank w j :=
  le_csSup (rank_bdd h j) (Set.mem_insert _ _)

lemma rank_ge (h : ∀ i, w i ≤ x) (hj : j < S.card) (hb : ∀ i ∈ S, b ≤ w i) :
    b ≤ rank w j := le_csSup (rank_bdd h j) (.inr ⟨S,hj,hb⟩)

lemma rank_mono (h : ∀ i, f i ≤ g i) (hg : ∀ i, g i ≤ x) (j : ℕ) :
    rank f j ≤ rank g j :=
  rank_le (rank_nn hg j) fun _ _ _ hj hb => rank_ge hg hj fun i hi => (hb i hi).trans (h i)

lemma decreasing (h : ∀ i, w i ≤ x) : Antitone (rank w) := by
  intro i j hij
  exact rank_le (rank_nn h _) fun _ _ _ hj hb => rank_ge h (hij.trans_lt hj) hb

/-- A rank comparison only requires embeddings of positive superlevel sets. -/
lemma inject_le {v : V → ℝ} (hv : ∀ i, v i ≤ x)
    (h : ∀ b : ℝ, 0 < b → ∀ S : Finset ι, (∀ i ∈ S, b ≤ w i) →
      ∃ e : ι → V, Set.InjOn e S ∧ ∀ i ∈ S, b ≤ v (e i)) (j : ℕ) :
    rank w j ≤ rank v j := by
  refine rank_le (rank_nn hv _) fun b hb S hj hs => ?_
  obtain ⟨e,he,h'⟩ := h b hb S hs
  refine rank_ge hv (S:=S.image e) (by rwa [card_image_of_injOn he]) ?_
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  exact h' i hi

lemma rank_zero (h : ∀ i ∉ S, w i = 0) (hj : S.card ≤ j) : rank w j ≤ 0 := by
  refine rank_le le_rfl fun b hb R hr hw => ?_
  have he : R ⊆ S := by
    intro i hi
    by_contra hn
    exact hb.not_ge ((hw i hi).trans_eq (h i hn))
  exact False.elim (hr.not_ge ((card_le_card he).trans hj))

end Bulk.PD

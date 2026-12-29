module

public import Bulk.BlockPrune

/-! # Sparse binary witnesses for simultaneous failures -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



variable {b j k : ℕ} {x y z : Point} {S T : Finset Point}

def Spaced (b : ℕ) (S : Finset Point) : Prop :=
  ∀ k y, (S ∩ descend b k y).card ≤ 2^k

lemma spaced_single (b : ℕ) (z : Point) : Spaced b {z} := by
  intro k y
  exact (Finset.card_le_card Finset.inter_subset_left).trans
    (by rw [Finset.card_singleton];exact Nat.one_le_pow k 2 (by decide))

lemma small_ancestor (h : k ≤ j) (hz : z ∈ descend b j x) (hz' : z ∈ descend b k y) :
    ∀ w ∈ descend b k y, w ∈ descend b j x := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm,descend_add] at hz ⊢
  obtain ⟨p,hp,he⟩ := Finset.mem_biUnion.mp hz
  have hy := descend_unique he hz'
  subst p
  exact fun w hw => Finset.mem_biUnion.mpr ⟨y,hp,hw⟩

lemma Spaced.join (h : Spaced b S) (ht : Spaced b T)
    (hS : S ⊆ descend b j x) (hT : T ⊆ descend b j y) (hne : x ≠ y)
    (hs : S.card ≤ 2^j) (ht' : T.card ≤ 2^j) : Spaced b (S ∪ T) := by
  intro k u
  rcases le_or_gt k j with h1|h1
  · by_cases he : (S ∩ descend b k u).Nonempty
    · obtain ⟨z,hz⟩ := he
      obtain ⟨hz,hz'⟩ := Finset.mem_inter.mp hz
      have hl : Disjoint T (descend b k u) :=
        Finset.disjoint_left.mpr fun w hw hw' =>
          hne (descend_unique (small_ancestor h1 (hS hz) hz' w hw') (hT hw))
      rw [Finset.union_inter_distrib_right,Finset.disjoint_iff_inter_eq_empty.mp hl,
        Finset.union_empty]
      exact h _ _
    · rw [Finset.union_inter_distrib_right,Finset.not_nonempty_iff_eq_empty.mp he,
        Finset.empty_union]
      exact ht _ _
  · refine (Finset.card_le_card Finset.inter_subset_left).trans
      ((Finset.card_union_le _ _).trans ((Nat.add_le_add hs ht').trans ?_))
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) h1

lemma Spaced.sparse (h : Spaced b S) {a : ℝ} (h2 : 2 ≤ a) (j : ℕ) :
    Sparse b a 1 j (flag S) := by
  intro k _ y
  rw [total,sum_flag,Finset.inter_comm,one_mul]
  exact (show ((S ∩ descend b k y).card:ℝ) ≤ (2:ℝ)^k by exact_mod_cast h k y).trans
    (pow_le_pow_left₀ (by norm_num) h2 k)

lemma Spaced.subset (h : Spaced b S) (ht : T ⊆ S) : Spaced b T :=
  fun k y => (Finset.card_le_card (Finset.inter_subset_inter ht (Finset.Subset.refl _))).trans (h k y)

end Bulk.Block

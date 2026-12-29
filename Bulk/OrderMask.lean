module

public import Bulk.OrderBase

/-! # Extracting a maximum and summing a finite decreasing rearrangement -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

variable {w : ι → ℝ} {S : Finset ι} {i : ι}

def mask (S : Finset ι) (w : ι → ℝ) (i : ι) := if i ∈ S then w i else 0

lemma mask_bound (S : Finset ι) (hx : 0 ≤ x) (h : ∀ i ∈ S, w i ≤ x) :
    ∀ i, mask S w i ≤ x := by
  intro i
  unfold mask
  split
  · exact h i ‹_›
  exact hx

lemma mask_nn (S : Finset ι) (w : ι → ℝ) (j : ℕ) : 0 ≤ rank (mask S w) j := by
  have h (i : ι) (hi : i ∈ S) : w i ≤ ∑ k ∈ S, |w k| :=
    (le_abs_self _).trans (single_le_sum (f:=fun k => |w k|) (fun k _ => abs_nonneg _) hi)
  exact rank_nn (mask_bound S (sum_nonneg fun _ _ => abs_nonneg _) h) j

lemma mask_hit (h : 0 < b) (he : b ≤ mask S w i) : i ∈ S ∧ b ≤ w i := by
  unfold mask at he
  split at he
  · exact ⟨‹_›,he⟩
  exact False.elim (h.not_ge he)

lemma mask_head (hi : i ∈ S) (hpos : 0 ≤ w i) (ht : ∀ k ∈ S, w k ≤ w i) :
    rank (mask S w) 0 = w i := by
  refine le_antisymm (rank_le hpos ?_) (rank_ge (mask_bound _ hpos ht)
    (S:={i}) (by simp) (by simp [mask,hi]))
  intro b hb R hR hh
  obtain ⟨k,hk⟩ := card_pos.mp hR
  exact (hh k hk).trans (mask_bound S hpos ht _)

lemma mask_tail (hi : i ∈ S) (hpos : 0 ≤ w i) (ht : ∀ k ∈ S, w k ≤ w i) (j : ℕ) :
    rank (mask S w) (j+1) = rank (mask (S.erase i) w) j := by
  refine le_antisymm (rank_le (mask_nn _ _ _) ?_) (rank_le (mask_nn _ _ _) ?_)
  · intro b hb R hj hh
    have he : j < (R.erase i).card := by
      by_cases h : i ∈ R
      · rw [card_erase_of_mem h];omega
      rw [erase_eq_of_notMem h];omega
    refine rank_ge (mask_bound (S.erase i) hpos fun k hk => ht k (mem_of_mem_erase hk)) he ?_
    intro k hk
    obtain ⟨hn,hk⟩ := mem_erase.mp hk
    obtain ⟨hm,he⟩ := mask_hit hb (hh k hk)
    rw [mask,ite_eq_left (mem_erase.mpr ⟨hn,hm⟩)]
    exact he
  intro b hb R hj hh
  have hn : i ∉ R := fun h => notMem_erase _ _ (mask_hit hb (hh i h)).1
  have he : j+1 < (insert i R).card := by rw [card_insert_of_notMem hn];omega
  refine rank_ge (mask_bound S hpos ht) he ?_
  intro k hk
  rcases mem_insert.mp hk with rfl|hk
  · obtain ⟨l,hl⟩ := card_pos.mp ((Nat.zero_le j).trans_lt hj)
    have hu := mask_hit hb (hh l hl)
    rw [mask,ite_eq_left hi]
    exact hu.2.trans (ht l (mem_of_mem_erase hu.1))
  have hu := mask_hit hb (hh k hk)
  rw [mask,ite_eq_left (mem_of_mem_erase hu.1)]
  exact hu.2

lemma mask_sum (hw : ∀ i, 0 ≤ w i) (S : Finset ι) :
    HasSum (rank (mask S w)) (∑ i ∈ S, w i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|he
    · subst S
      have hz : rank (mask ∅ w) = fun _ => 0 := by
        funext k
        exact le_antisymm (rank_zero (S:=∅) (by simp [mask]) (by simp)) (mask_nn _ _ _)
      rw [hz,sum_empty]
      exact hasSum_zero
    obtain ⟨i,hi,ht⟩ := exists_max_image S w he
    rw [← add_sum_erase _ w hi,← mask_head hi (hw i) ht]
    apply (hasSum_nat_add_iff' 1).mp
    simp only [sum_range_one,mask_tail hi (hw i) ht,add_sub_cancel_left]
    exact ih _ (erase_ssubset hi)

end Bulk.PD

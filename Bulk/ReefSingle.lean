module

public import Bulk.ReefEnergy

/-! # One deleted label and the possible double counting among several labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}

@[simp] lemma lower_one : lower ({0} : Finset (Fin (n+1))) = ∅ := by ext i; simp

lemma single_cut (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (P : Vec Space (n+1)) (i : Fin (n+1)) :
    retained v L m {i} P = energy v L m (rest i P) := by
  have he := retained_rel v L m {0} P (swap 0 i)
  rw [image_singleton,swap_apply_left,retained_zero _ _ _ (mem_singleton_self _),
    lower_one,retained_empty] at he
  exact he

lemma field_identity (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (P : Vec Space (n+1)) (i : Fin (n+1)) :
    energy v L m P - retained v L m {i} P = field v L m P i := by
  have he := energy_split v L m (P ∘ swap 0 i)
  rw [FieldBound.energy_comp_equiv,field_rel,swap_apply_left] at he
  rw [single_cut,he]
  exact add_sub_cancel_right _ _

lemma count_cost (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (P : Vec Space n) (S : Finset (Fin n)) :
    (∑ i ∈ S, field v L m P i) ≤ 2*(energy v L m P-retained v L m S P) := by
  have hs : 2*(energy v L m P-retained v L m S P) =
      ∑ i, ∑ l, (link v L m P i l - if i ∈ S ∨ l ∈ S then 0 else link v L m P i l) := by
    simp only [energy,retained,link,sum_sub_distrib];ring
  rw [hs]
  conv_lhs => rw [← univ_inter S,← filter_mem_eq_inter,sum_filter]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ S
  · simp [hi,field]
  simp only [hi,ite_false,false_or]
  refine sum_nonneg fun l _ => ?_
  split <;> simp [link_nonneg]

end Bulk.Reef

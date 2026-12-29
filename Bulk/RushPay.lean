module

public import Bulk.RushHit

/-! # The deficit of a packing is bounded by the number of detected points -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rush
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Filter Topology Lagoon Current Pond Cane
open scoped ENNReal Nat
open Classical
variable {L T t s a b h c d ε R A K : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {i : Fin n} {O : Fin m → Space}
    {S : Finset (Fin n)}

lemma loss_mark (L R b K : ℝ) (o : Space) (P : Vec Space (n+1)) :
    ENNReal.ofReal (loss L R b K o P) ≤
      ∑ i, disk L (2*R) o (P i) * mark L R b K o P i := by
  by_cases hc : num L R o P ≤ K
  · let S := starts L (2*R) o P
    let J := alone L R b K o P
    have hj : J ⊆ S := filter_subset _ _
    have hh : loss L R b K o P ≤ ((S \ J).card:ℝ) := by
      rw [card_sdiff_of_subset hj,Nat.cast_sub (card_le_card hj)]
      refine le_trans (min_le_left _ _) ?_
      rw [num_card]
      exact sub_le_sub_left (rank_ge (clear_alone hc b)) _
    refine (ENNReal.ofReal_le_ofReal hh).trans ?_
    have he : (((S \ J).card:ℕ):ℝ≥0∞) =
        ∑ i : Fin (n+1), if i ∈ S \ J then (1:ℝ≥0∞) else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    rw [ENNReal.ofReal_natCast,he]
    refine sum_le_sum fun i _ => ?_
    split
    · rename_i hi
      obtain ⟨hs,hn⟩ := mem_sdiff.mp hi
      rw [disk,if_pos ((mem_filter.mp hs).2),one_mul]
      exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨hs,h⟩)
    exact bot_le
  have hh : loss L R b K o P ≤ 0 :=
    le_trans (min_le_right _ _) (max_le le_rfl (by linarith))
  rw [ENNReal.ofReal_of_nonpos hh]
  exact bot_le

lemma collect (L R b K : ℝ) (O : Fin m → Space) (P : Vec Space (n+1)) :
    ENNReal.ofReal (damage L R b K O (n+1) P) ≤ ∑ i,
      tests (roots L R O) (witness L R b (ENNReal.ofReal K) O) i P := by
  rw [damage,ENNReal.ofReal_sum_of_nonneg (fun j _ => loss_nn _ _ _ _ _ _)]
  refine (sum_le_sum fun j _ => loss_mark L R b K (O j) P).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [tests,witness,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mark,Bay.rest]
  by_cases hi : Inside L (2*R) (O j) (P i)
  · have h₁ : 1 ≤ roots L R O (P i) := by
      unfold roots
      refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ j))
      rw [disk,if_pos hi]
    exact (one_mul _).symm.trans_le (mul_le_mul_left h₁ _)
  simp [disk,hi]

end Bulk.Rush

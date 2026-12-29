module

public import Bulk.OrderMask

/-! # No loss of mass under sorting, including summable infinite families -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

variable {w f g : ι → ℝ} {S : Finset ι}

lemma mask_le (hw : ∀ i, 0 ≤ w i) (S : Finset ι) (i : ι) : mask S w i ≤ w i := by
  unfold mask;split
  · exact le_rfl
  exact hw i

lemma rank_witness (hb : 0 ≤ b) (h : b < rank w j) :
    ∃ S : Finset ι, j < S.card ∧ ∀ i ∈ S, b < w i := by
  by_contra hn
  apply h.not_ge
  refine rank_le hb fun x hx S hj he => ?_
  exact le_of_not_gt fun hh => hn ⟨S,hj,fun i hi => hh.trans_le (he i hi)⟩

lemma rank_tendsto (hw : ∀ i, 0 ≤ w i) (h : ∀ i, w i ≤ x) (j : ℕ) :
    Tendsto (fun S : Finset ι => rank (mask S w) j) atTop (𝓝 (rank w j)) := by
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · rcases lt_or_ge y 0 with h'|h'
    · exact Eventually.of_forall fun S => h'.trans_le (mask_nn S w _)
    obtain ⟨z,hyz,hz⟩ := exists_between hy
    obtain ⟨S,hj,hS⟩ := rank_witness (h'.trans hyz.le) hz
    filter_upwards [eventually_ge_atTop S] with R hr
    exact hyz.trans_le (rank_ge (fun i => (mask_le hw R i).trans (h i)) hj fun i hi => by
      rw [mask,ite_eq_left (hr hi)]; exact (hS i hi).le)
  exact Eventually.of_forall fun S => (rank_mono (mask_le hw S) h j).trans_lt hy

lemma rank_sum (hw : ∀ i, 0 ≤ w i) (hs : Summable w) :
    HasSum (rank w) (∑' i, w i) := by
  have hu : ∀ i, w i ≤ ∑' k, w k := fun i => hs.le_tsum i (fun j _ => hw j)
  have hn : 0 ≤ rank w := rank_nn hu
  have hl (R : Finset ℕ) : ∑ j ∈ R, rank w j ≤ ∑' i, w i := by
    apply le_of_tendsto_of_tendsto'
      (tendsto_finsetSum R (fun j _ => rank_tendsto hw hu j)) hs.hasSum
    intro S
    have h := mask_sum hw S
    exact (h.summable.sum_le_tsum R (fun _ _ => mask_nn _ _ _)).trans_eq h.tsum_eq
  have ht := summable_of_sum_le hn hl
  have he : (∑' j, rank w j) = ∑' i, w i := by
    refine le_antisymm (Real.tsum_le_of_sum_le hn hl) (Real.tsum_le_of_sum_le hw ?_)
    intro S
    have h := mask_sum hw S
    exact h.tsum_eq.ge.trans (h.summable.tsum_le_tsum (rank_mono (mask_le hw _) hu) ht)
  exact he ▸ ht.hasSum

lemma sum_finite [Fintype ι] (hw : ∀ i, 0 ≤ w i) :
    HasSum (rank w) (∑ i, w i) := by
  simpa only [tsum_fintype] using rank_sum hw (hasSum_fintype w).summable

end Bulk.PD

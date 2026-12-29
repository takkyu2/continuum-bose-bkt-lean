module

public import Bulk.CoveBreak

/-! # Domination by a pair of free steps -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

open Half

lemma couple_le (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (x z u : Space) :
    couple hv hL ht x z u ≤ hop L t x z * hop L t z u := by
  rw [couple,pair_sum,hop,hop,pheat,pheat,← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  rw [lifted]
  refine (ENNReal.ofReal_le_ofReal ((isDominated_planeKernel hv.measurable L ht).le _ _)).trans_eq ?_
  simp only [Unfold.ofReal_freeKernel ht,Fin.prod_univ_succ,univ_eq_empty,prod_empty,mul_one,duo,
    put_zero,put_succ,add_sub_right_comm]

lemma couple_hop (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hs : 0 < s)
    (x y : Space) :
    (∫⁻ z in cell L, ∫⁻ u in cell L, couple hv hL ht x z u * hop L s u y) ≤
      hop L (t+t+s) x y := by
  rw [add_assoc,← lintegral_hop_mul_hop hL ht (add_pos ht hs)]
  refine lintegral_mono fun z => ?_
  rw [← lintegral_hop_mul_hop hL ht hs,
    ← lintegral_const_mul _ (by fun_prop)]
  exact lintegral_mono fun u => (mul_le_mul_left (couple_le hv hL ht x z u) _).trans_eq
    (mul_assoc _ _ _)

end Bulk.Cove

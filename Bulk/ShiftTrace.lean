module

public import Bulk.ShiftTail

/-! # Separating the target atom from the tail in the canonical trace -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Classical
open scoped ENNReal
open Bulk.Cut

open Bulk.Vector Bulk.Limit Bulk.Block
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}
open Bulk.Winding Bulk.Cube Bulk.Axes
open scoped Nat
variable {z : Space} {w : Fin 3 → ℤ} {D J H t : ℝ}

lemma price_trace (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hz : Function.Injective (code z)) (hD : 0 < D) (hJ : 0 ≤ J) :
    closedSum L n (fun u => price z w D J (projected z u)) (planeKernel v L (1/T)) ≤
      (∑ i, moment v L T n (basis i)) / D^2 +
      J * (windProb v L T n w * (partitionFunction v L T n 0).re) := by
  have ht := one_div_pos.mpr hT
  have hp := Tag.partition_pos hv hL hT n
  let f := fun i (g : Move n) => wt v L (1/T) g * projected (basis i) g.shift ^ 2
  have hf (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) : Summable (f i) :=
    sum_finite hv hL hT n (basis i)
  have hs : Summable (fun g => ∑ i, f i g) := by
    simp only [Fin.sum_univ_three]
    exact ((hf 0 (Finset.mem_univ _)).add (hf 1 (Finset.mem_univ _))).add (hf 2 (Finset.mem_univ _))
  have ha : Summable (fun g : Move n => if wind g = w then wt v L (1/T) g else 0) := by
    refine Summable.of_norm_bounded (wt_summable hv hL ht n).norm fun g => ?_
    split <;> simp
  have hb : Summable fun g : Move n => wt v L (1/T) g * price z w D J (projected z g.shift) :=
    Summable.of_nonneg_of_le (fun g => mul_nonneg (wt_pos hv L ht g) (price_nn hJ _))
      (fun g => mul_le_mul_of_nonneg_left (price_le hJ _) (wt_pos hv L ht g))
      ((wt_summable hv hL ht n).mul_right (1+J))
  rw [pay_move hv hL hT (fun u => price_nn hJ _) (fun u => price_le hJ _),prob_eq hv hL hT,
    div_mul_cancel₀ _ hp.ne']
  unfold moment atom
  rw [← Finset.mul_sum,← Summable.tsum_finsetSum hf,mul_div_assoc,mul_left_comm J,← mul_add,
    ← tsum_div_const]
  conv_rhs => rw [← tsum_mul_left,← (hs.div_const (D^2)).tsum_add (ha.mul_left J)]
  refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun g => ?_) hb
    ((hs.div_const _).add (ha.mul_left _))) (by positivity)
  dsimp only [f]
  rw [← Finset.mul_sum,mul_div_assoc]
  have hh := mul_le_mul_of_nonneg_left (real_code (w:=w) (J:=J) g.shift hz hD) (wt_pos hv L ht g)
  rw [mul_add] at hh
  refine hh.trans_eq ?_
  unfold wind
  split <;> ring

end Bulk.RelayShift

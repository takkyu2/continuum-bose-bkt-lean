module

public import Bulk.FluxMean

/-! # Thermal bound for a menu of tests indexed by winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Flux
open MeasureTheory RareArms Chessboard Kernel Block Finset
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}


open Limit

lemma mean_nn {F : Test n} (hf : ∀ w π, 0 ≤ F w π) (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) :
    0 ≤ mean v L T F := by
  refine div_nonneg (mul_nonneg (by positivity) (sum_nonneg fun π _ =>
    tsum_nonneg fun u => mul_nonneg (hf _ π) ?_)) (Tag.partition_pos hv hL hT _).le
  exact shiftTrace_nonneg (isDominated_planeKernel hv.measurable L (one_div_pos.mpr hT)) u

lemma physical {F : Test n} (hf : ∀ w π, 0 ≤ F w π) (hd : Limited F)
    (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) :
    weighted L F (exactHeat hv hL (one_div_pos.mpr hT) n) =
    ENNReal.ofReal (mean v L T F * (partitionFunction v L T n 0).re) := by
  have := isFiniteMeasure_cellVol hL n
  have ht := one_div_pos.mpr hT
  have hp := isDominated_planeKernel (ι:=Fin n) hv.measurable L ht
  let G := exactHeat hv hL ht n
  rw [mean,boseMean,div_mul_cancel₀ _ (Tag.partition_pos hv hL hT _).ne',
    ← inv_factorial_mul_ofReal,ENNReal.ofReal_sum_of_nonneg]
  swap
  · exact fun π _ => tsum_nonneg fun u => mul_nonneg (hf _ π) (shiftTrace_nonneg hp u)
  unfold weighted observe
  rw [lintegral_finsetSum _ fun π _ => point_meas _ _ π _]
  refine congrArg _ (sum_congr rfl fun π _ => ?_)
  have hm (u : Lifts n) : Measurable fun X => G.1 X (addLift L u (X ∘ π)) :=
    G.measurable_comp measurable_id ((addLift_meas L u).comp (measurable_relabel π measurable_id))
  have h := (isFrame_closed hL n π).tsum_lintegral hp hL ht (hd.allowed π) (fun _ => hf _ π)
  conv_lhs at h => rw [Slab.cellVol_eq]
  refine Eq.trans ?_ h
  simp only [point]
  rw [lintegral_tsum fun u =>
    ((hm u).mul_const (ENNReal.ofReal (F (∑ i, u i) π))).aemeasurable]
  exact tsum_congr fun u => lintegral_mul_const _ (hm u)

lemma exact_time (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hT : 0 < T)
    (he : 2^q*t = 1/T) (n : ℕ) :
    dyadicPow q (exactHeat hv hL ht n) = exactHeat hv hL (one_div_pos.mpr hT) n := by
  rw [exact_at]
  congr 1

lemma wrap_exact (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) :
    wrap L (exactHeat hv hL ht n) = heat hv hL ht n := rfl

lemma wrap_widen (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ) (i : Fin (n+1)) :
    wrap L (widen hv hL ht r i) = markedHeat hv hL ht r i := by
  rw [widen,wrap_relabel,wrap_loose,markedHeat]

set_option maxHeartbeats 800000 in
lemma test_bound {F : Test (n+1)} (hf : ∀ w, Estimate (F w) k a) (hd : Limited F)
    (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hD : 0 < D)
    (hη : 0 < η) (h₁ : T ≤ D^2) (h₂ : 1 ≤ D*L) (hn : D^3*L^3/2 ≤ ((n+1:ℕ):ℝ))
    (hn' : ((n+1:ℕ):ℝ) ≤ 2*D^3*L^3)
    (ht : 0 < t) (he : 2^(q+2)*t = 1/T)
    (hcost : 17 * insertionCost v (D^3) T 2 ≤ Real.exp (2*η)^(2^(q+1))) :
    k * mean v L T F + 3 * ((n+1:ℕ):ℝ) ≤ a + Fintype.card (Palette L (η*Real.sqrt t/2)) +
        3 * ((n+1:ℕ):ℝ) * (cost η ^ 2 * Real.exp (2*η)) := by
  let s := η*Real.sqrt t/2
  have ha : 0 < s := by unfold s; positivity
  have hb := one_div_pos.mpr hT
  have hr : 0 < 1+η := by positivity
  have hs : ∀ u, ∀ y ∈ bins L s u, ∀ z ∈ bins L s u, ‖y-z‖ ≤ η*Real.sqrt t := by
    intro u y hy z hz
    exact (bins_small ha u _ hy _ hz).trans_eq (by unfold s; ring)
  have hw (i : Fin (n+1)) :
      tr (dyadicPow (q+2) (wrap L (widen hv hL ht (1+η) i))) ≤
        ENNReal.ofReal (Real.exp (2*η)) ^ (2^(q+1)) *
          tr (dyadicPow (q+2) (wrap L (exactHeat hv hL ht (n+1)))) := by
    rw [wrap_widen,wrap_exact,markedHeat,relabel_pow,tr_relabel,wide_at hv hL ht hb he hr,
      heat_at hv hL ht hb he,← ENNReal.ofReal_pow (Real.exp_pos _).le]
    exact (wide_ratio hv hL hT hD hη h₁ h₂ hn hn').trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcost) _)
  have hf' : ∀ w π, 0 ≤ F w π := fun w => (hf w).nonneg
  have h := kernel_bound hf (bins_part ha L) hL (heat_invariant hv hL ht _) (exact_star hv hL ht _)
    (widen_star hv hL ht (1+η)) (heat_periodic hv hL ht _)
    (fun i => (loose_periodic hv hL ht (1+η) n).relabel (swap 0 i)) (exact_envelope hv hL ht hη n hs)
    q (heat_perm hv hL ht _) (heat_star hv hL ht _) (fun i => by
      rw [wrap_widen,marked_star]) hw
  rw [wrap_exact,heat_at hv hL ht hb he,exact_time hv hL ht hT he,physical hf' hd hv hL hT,heat_tr hv hL hT] at h
  exact real_bound (mean_nn hf' hv hL hT) (Tag.partition_pos hv hL hT _) (cost_pos hη)
    (Real.exp_pos _) (hf 0).lower n k _ h

end Bulk.Half.Flux

module

public import Bulk.BrookPay
public import Bulk.LagoonDisk

/-! # Confinement localizes the mean interaction with the surrounding gas -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}
open BoseGas2D.Gas (links pairSum)
open BoseGas2D.Gas.LoopBounds
open Kernel Limit
variable (f : Fit p s h)
include f

open Lagoon Shoal

omit f in
lemma local_room (hv : IsRepulsive v) (hL : 0 < L) (hc : ball o (radius s) ⊆ cell L)
    (hr : ∀ z, radius s < ‖z‖ → v z = 0) (y : Space) :
    (∫⁻ x, pairValue v L (x-y) ∂room s o) ≤
      disk L (2*radius s) o y * ENNReal.ofReal (strength v) := by
  by_cases hy : Inside L (2*radius s) o y
  · rw [disk,if_pos hy,one_mul]
    exact pair_room hv hL hc y
  suffices (∫⁻ x, pairValue v L (x-y) ∂room s o) = 0 from this.le.trans zero_le
  unfold room
  rw [← lintegral_zero (μ:=volume.restrict (ball o (radius s)))]
  apply setLIntegral_congr_fun measurableSet_ball
  intro x hx
  change pairValue v L (x-y) = 0
  rw [pairValue_eq hv.even]
  refine ENNReal.tsum_eq_zero.mpr fun u => ?_
  apply hr
  have he := Choice.torusNorm_le L (x-y) u
  have ht := Choice.torusNorm_triangle L (x-y) (o-x)
  rw [add_comm (x-y),sub_add_sub_cancel,Choice.torusNorm_sub_comm L o y] at ht
  rw [mem_ball,dist_comm,dist_eq_norm] at hx
  unfold Inside at hy
  linarith

lemma Fit.cross (hv : IsRepulsive v) (hL : 0 < L) (hc : ball o (radius s) ⊆ cell L)
    (hr : ∀ z, radius s < ‖z‖ → v z = 0)
    (he : j+1 = 2*r) (hn : 2*p ≤ k*r) (a : Fin k) (i : Fin (j+1)) (y : Space) :
    (∫⁻ w, loop h j k w * pairValue v L (w a i - y) ∂law o s j k) ≤
      zed (path o s h) (k*r) *
        (ENNReal.ofReal (G^2 * heat s 0 * strength v) * disk L (2*radius s) o y) := by
  have hm : Measurable (fun x => pairValue v L (x-y)) :=
    (measurable_pairValue hv.measurable L).comp (by fun_prop)
  rw [position o s h a i hm,show k*(j+1) = 2*(k*r) by rw [he];ring]
  refine le_trans (lintegral_mono fun x => mul_le_mul_right (f.diag o hn x x)
    (pairValue v L (x-y))) ?_
  rw [lintegral_mul_const _ hm,ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (peak_pos f.pos).le),
    ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow G_pos.le]
  exact (mul_le_mul_left (local_room hv hL hc hr y) _).trans_eq (by ring)

end Bulk.Brook

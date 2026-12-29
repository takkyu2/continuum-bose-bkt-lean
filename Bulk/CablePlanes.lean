module

public import Bulk.CableFold
public import Bulk.CableShort

/-! # An exact expression in terms of shifted terminal points -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cable
open MeasureTheory Finset Unfold Limit Kernel Classical Filter Topology
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum)
open BoseGas2D.Gas.Phase (loss loss_nonneg measurable_loss wave norm_wave)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t h r β C R : ℝ} {n m j k l : ℕ}
    {x y z : Space} {π : Perm (Fin n)} {P : Paths n j} {u : Fin n → Fin 3 → ℤ}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}


def part (v : Space → ℝ≥0∞) (L h : ℝ) (l j : ℕ) (z : Space)
    (π : Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) :=
  ∫⁻ P : Paths n j, weight v L h l π u P * Track.lossAt L z π P
    ∂Measure.pi fun _ => planeLegs L j

lemma expr (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (l n j : ℕ) (z : Space) :
    Anchor.grid v L h l n j (Track.lossAt L z) =
      (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin n), ∑' u, part v L h l j z π u := by
  unfold Anchor.grid
  have hm (π : Perm (Fin n)) : Measurable (fun P : Paths n j =>
      Track.lossAt L z π P * Harbor.full v L h l π P) :=
    (loss_meas L z π).mul (Harbor.full_meas hv L h l j π)
  rw [lintegral_finsetSum _ (fun π _ => hm π)]
  refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
  rw [← fold hv hL hh]
  simp_rw [← ENNReal.tsum_mul_right]
  exact lintegral_tsum fun u => ((measurable_gasWeight hv L h l j n π u).mul
    (loss_meas L z π)).aemeasurable

end Bulk.Cable

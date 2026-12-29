module

public import Bulk.CablePeriod

/-! # Folding the principal phase observable one grid point at a time -/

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


def weight (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (π : Perm (Fin n))
    (u : Fin n → Fin 3 → ℤ) (P : Paths n j) :=
  (∏ i, liftKernel L h (u i) (P i) (P (π i))) *
    ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h l) P))

lemma loss_meas (L : ℝ) (z : Space) (π : Perm (Fin n)) :
    Measurable (Track.lossAt (j:=j) L z π) :=
  (measurable_loss.comp (Gauge.measurable_phase ..)).ennreal_ofReal

lemma fold (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (l : ℕ)
    (z : Space) (π : Perm (Fin n)) (j : ℕ) :
    (∫⁻ P : Paths n j, (∑' u, weight v L h l π u P) * Track.lossAt L z π P
      ∂Measure.pi fun _ => planeLegs L j) =
    ∫⁻ P : Paths n j, Track.lossAt L z π P * Harbor.full v L h l π P
      ∂Measure.pi fun _ => cellLegs L j := by
  have hq := measurable_ofReal_periodicHeat hL hh
  have hs (P : Paths n j) : ∑' u, weight v L h l π u P =
      (∏ i, ∑' a, liftKernel L h a (P i) (P (π i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h l) P)) := by
    rw [Unfold.prod_tsum (fun i a => liftKernel L h a (P i) (P (π i))),← ENNReal.tsum_mul_right]
    rfl
  simp_rw [hs,tsum_liftKernel hL hh,prod_mul_distrib,mul_assoc]
  simp_rw [mul_comm (Track.lossAt ..),Harbor.full,Shore.dens,← LoopBounds.legKernel_eq_blockKernel hL hh,
    links,legKernel_split,prod_mul_distrib,mul_assoc]
  refine fold_family (moved (j:=j) L) (fun _ => 0) (fun w => by ext; simp [moved,period_zero])
    (measurable_steps (by fun_prop) j) (measurable_steps hq j)
    (fun G hG hp => fold_leg hL hh j hG hp) n ?_ fun a w => ?_
  · refine Measurable.mul (Finset.measurable_fun_prod _ fun i _ => hq.comp (by fun_prop))
      (((Unfold.measurable_pairSum hv L h l).neg.exp.ennreal_ofReal).mul (loss_meas ..))
  rw [periodic hL]
  unfold moved
  rw [pairSum_add_period]
  refine congrArg (· * _) (prod_congr rfl fun i _ => ?_)
  rw [← periodicHeat_add_period L h (w (π i) 0 - w i (Fin.last j)) (a (π i) 0 - a i (Fin.last j)),
    period_sub]
  rw [add_sub_add_comm]

end Bulk.Cable

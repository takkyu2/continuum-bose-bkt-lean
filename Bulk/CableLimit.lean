module

public import Bulk.CableTrace

/-! # Bridge from the principal grid observable to the canonical twisted trace -/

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


lemma negligible (n : ℕ) (K : ℝ) :
    Tendsto (fun j => error n j * ENNReal.ofReal K) atTop (𝓝 0) := by
  have hx : Tendsto (fun j : ℕ => (j+1:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hh : Tendsto tiny atTop (𝓝 0) := by
    unfold tiny
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hx)
  let c := (n:ℝ≥0∞) * 4^n * 2 * ENNReal.ofReal K
  have hc : c ≠ ∞ := by unfold c;finiteness
  have he (j : ℕ) : error n j * ENNReal.ofReal K = c*tiny j := by unfold error c;ring
  simp_rw [he]
  simpa using ENNReal.Tendsto.const_mul hh (Or.inr hc)

lemma converge (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space) :
    Tendsto (fun j => ENNReal.ofReal (closedSum L n (Vector.tariff z)
      (Vector.timeSlice v L T (cutoff hv hL) j n))) atTop
      (𝓝 (ENNReal.ofReal ((partitionFunction v L T n 0).re -
        (twistedZ v L T n z (2*Real.pi)).re))) := by
  have ht := one_div_pos.mpr hT
  rw [← Vector.trace_loss hv.measurable hL hT]
  refine (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_closedSum hL ht
    (Vector.isWeight_tariff z) (isDominated_gridKernel hv.measurable L ht (cutoff hv hL)) ?_)
  intro X Y
  rw [Kernel.plane_eq hv hL ht]
  exact tendsto_gridKernel_energy hv.measurable L ht (cutoff hv hL) X Y

lemma transfer (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (ht : 128*(1/T) ≤ L^2) (n : ℕ) (z : Space) {a : ℝ}
    (he : ∀ᶠ j in atTop, ENNReal.ofReal a * Quay.sample hv hL T n j (fun _ _ => 1) ≤
      Quay.sample hv hL T n j (Track.lossAt L z)) :
    (twistedZ v L T n z (2*Real.pi)).re ≤ (1-a) * (partitionFunction v L T n 0).re := by
  have hh := (converge hv hL hT n z).add
    (negligible n (closedSum L n (fun _ => 1) (freeKernel (2*(1/T)))))
  rw [add_zero] at hh
  have hu := le_of_tendsto_of_tendsto (ENNReal.Tendsto.const_mul (Quay.unit hv hL hT n)
    (Or.inr (ENNReal.ofReal_ne_top (r:=a)))) hh
    (he.mono fun j hj => hj.trans (grid_le hv hL hT ht n j z))
  have hp := Tag.partition_pos hv hL hT n
  have hx : 0 ≤ (partitionFunction v L T n 0).re - (twistedZ v L T n z (2*Real.pi)).re := by
    rw [← Vector.trace_loss hv.measurable hL hT]
    exact closedSum_nonneg (isDominated_planeKernel hv.measurable L (one_div_pos.mpr hT))
      (fun _ => loss_nonneg _)
  rw [Surf.Z,mul_comm,← ENNReal.ofReal_mul hp.le,ENNReal.ofReal_le_ofReal_iff hx] at hu
  linarith

end Bulk.Cable

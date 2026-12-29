module

public import Bulk.CablePeriod

/-! # The integrated lift of short increments equals the winding phase -/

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


def Small (L : ℝ) (w : Leg j) (y : Space) :=
  ∀ t, ‖Gauge.after w y t - w t‖ < L/2

lemma phase (hL : 0 < L) (z : Space) (w : Leg j) (y : Space) (hs : Small L w y) :
    Gauge.segment L z w y = Dial.read L z y - Dial.read L z (w 0) := by
  refine Eq.trans ?_ (Gauge.telescope w y (Dial.read L z))
  refine sum_congr rfl fun t _ => ?_
  rw [Dial.cost,Dial.direct hL _ 0 (by rw [period_zero,add_zero];exact hs t),period_zero,
    add_zero,Dial.read_sub]

lemma exact_phase (hL : 0 < L) (z : Space) (π : Perm (Fin n))
    (u : Fin n → Fin 3 → ℤ) (P : Paths n j)
    (hs : ∀ i, Small L (P i) (P (π i) 0 + period L (u i))) :
    Gauge.phase L z π P = projected z u := by
  have hh (i : Fin n) :
      Gauge.segment L z (P i) (P (π i) 0) =
        Dial.read L z (P (π i) 0 + period L (u i)) - Dial.read L z (P i 0) := by
    rw [← phase hL z _ _ (hs i),← shift hL z (P i) (P (π i) 0) (fun _ => 0) (u i)]
    have he : moved L (fun _ => 0) (P i) = P i := by funext; simp [moved,period_zero]
    rw [he]
  simp only [Gauge.phase,hh,sum_sub_distrib]
  have ht := Vector.level_move z hL ⟨π,u⟩ (fun i => P i 0)
  exact sub_eq_iff_eq_add.mpr (ht.trans (add_comm ..))

end Bulk.Cable

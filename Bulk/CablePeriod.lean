module

public import Bulk.TrackLate
public import Bulk.TwistPass
public import Bulk.Unfold

/-! # Periodicity of the short-step observation -/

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


def moved (L : ℝ) (a : Fin (j+1) → Fin 3 → ℤ) (w : Leg j) : Leg j :=
  fun i => w i + period L (a i)

lemma lift_period (hL : 0 < L) (x : Space) (u : Fin 3 → ℤ) :
    Dial.lift L (x + period L u) = Dial.lift L x := by
  have hw : Dial.wrap L (x + period L u) = Dial.wrap L x + u := by
    funext i
    have h : ((x + period L u) i + L/2) / L = (x i + L/2) / L + (u i:ℝ) := by
      rw [PiLp.add_apply,period_apply]
      field_simp
      ring
    change ⌊((x + period L u) i + L/2) / L⌋ = ⌊(x i + L/2) / L⌋ + u i
    rw [h,Int.floor_add_intCast]
  rw [Dial.lift,Dial.lift,hw,period_add];abel

lemma relative (hL : 0 < L) (z x y : Space) (u w : Fin 3 → ℤ) :
    Dial.cost L z (x+period L u) (y+period L w) = Dial.cost L z x y := by
  rw [Dial.cost,Dial.cost,show y+period L w-(x+period L u) = y-x+period L (w-u) by
    rw [period_sub];abel,lift_period hL]

lemma shift (hL : 0 < L) (z : Space) (w : Leg j) (y : Space)
    (a : Fin (j+1) → Fin 3 → ℤ) (b : Fin 3 → ℤ) :
    Gauge.segment L z (moved L a w) (y + period L b) = Gauge.segment L z w y := by
  refine sum_congr rfl fun i _ => ?_
  unfold Gauge.after nextPoint moved
  by_cases hi : i.val < j
  · simp only [dite_eq_left hi,relative hL]
  simp only [dite_eq_right hi,relative hL]

lemma periodic (hL : 0 < L) (z : Space) (π : Perm (Fin n)) (P : Paths n j)
    (a : Fin n → Fin (j+1) → Fin 3 → ℤ) :
    Track.lossAt L z π (fun i => moved L (a i) (P i)) = Track.lossAt L z π P := by
  unfold Track.lossAt Gauge.phase
  exact congrArg (fun t => ENNReal.ofReal (loss t)) (sum_congr rfl fun i _ =>
    shift hL z (P i) _ (a i) (a (π i) 0))

end Bulk.Cable

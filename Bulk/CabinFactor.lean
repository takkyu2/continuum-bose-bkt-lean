module

public import Bulk.CabinFamily

/-! # Taking out the product of the one-string weights -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)
open BoseGas2D.Gas (pairSum)
open Basin (fac fac_fin)
variable {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
open Haven
variable [Fintype ι] [DecidableEq ι] {X Y : ι → Space} {G : SimpleGraph ι} {q : ℝ}


def gross (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r : ℝ) (l : ℕ)
    (E : Paths m j) (X Y : ι → Space) :=
  ∫⁻ P, (∏ i, fac (-cost v L h l E (P i))) * fac (-pairSum (cross v L h l) P)
    ∂Measure.pi (fun i => room ha L h r (X i) (Y i))

def base (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r : ℝ) (l : ℕ)
    (E : Paths m j) (X Y : ι → Space) :=
  ∏ i, lump ha v L h r l E (X i) (Y i)

lemma Fit.finite (f : Fit ha v C R L h r s A H) (x y : Space) :
    IsFiniteMeasure (room ha L h r x y) := by
  constructor
  have hL : 0 < L := lt_of_le_of_lt (by positivity) f.box
  exact (room_le ha L h r x y Set.univ).trans_lt (by
    rw [mass ha hL f.step]
    exact (cap f.box (duration_pos f.step _) le_rfl _ _).trans_lt ENNReal.ofReal_lt_top)

lemma Fit.factor (f : Fit ha v C R L h r s A H)
    (e : ∀ i, Link L h r s H (k+1) E (X i) (Y i)) (l : ℕ) :
    gross ha v L h r l E X Y = base ha v L h r l E X Y *
      (system f.meas L f.step l (k+1) j).mass (kernels ha v L h r l E X Y) := by
  letI : ∀ i, IsFiniteMeasure (room ha L h r (X i) (Y i)) := fun _ => f.finite _ _
  exact ArmExpansion.lintegral_prod_mul (fun i => room ha L h r (X i) (Y i))
    (fun _ => density_meas f.meas L h l E (k+1))
    (k:=fun i => lump ha v L h r l E (X i) (Y i)) (fun _ => rfl)
    (fun i => (f.pos (e i) l).ne') (fun _ => f.fin l _ _ _)
    ((system f.meas L f.step l (k+1) j).raw_meas (ι:=ι))

end Bulk.Cabin

module

public import Bulk.CabinExpand

/-! # Rows outside the exceptional set enter only through their one-string weights -/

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


lemma Fit.same (f : Fit ha v C R L h r s A H)
    {X' Y' : ι → Space} {S : Finset ι}
    (e : ∀ i, Link L h r s H (k+1) E (X i) (Y i))
    (e' : ∀ i, Link L h r s H (k+1) E (X' i) (Y' i))
    (hx : ∀ i ∈ S, X i = X' i) (hy : ∀ i ∈ S, Y i = Y' i)
    (G : SimpleGraph ι) (l : ℕ) (q : ℝ) :
    remainder ha f.meas L f.step r l E X Y G q S =
      remainder ha f.meas L f.step r l E X' Y' G q S := by
  letI : ∀ i, IsProbabilityMeasure (kernels ha v L h r l E X Y i) := fun i => f.probability (e i) l
  letI : ∀ i, IsProbabilityMeasure (kernels ha v L h r l E X' Y' i) := fun i => f.probability (e' i) l
  have he : ∀ i ∈ S, kernels ha v L h r l E X Y i = kernels ha v L h r l E X' Y' i := by
    intro i hi
    simp only [kernels,hx i hi,hy i hi]
  exact (system f.meas L f.step l (k+1) j).restrict _ G q S he (fun _ _ _ _ => Iff.rfl)

end Bulk.Cabin

module

public import Bulk.CabinApart

/-! # Uniform exclusion expansion for a bounded number of neighboring strings -/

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


structure Loose (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞)
    (C R L h r s A H b q D : ℝ) : Prop extends Fit ha v C R L h r s A H where
  sep : 0 < b
  posq : 0 < q
  halfq : q ≤ 1/2
  degree : 1 ≤ D
  small : Inward.rate C (inflation s C A H) b (duration h j) (duration h a) ≤ price q D

structure Family (L h r s H b D : ℝ) (n : ℕ) (E : Paths m j) (X Y : ι → Space)
    (G : SimpleGraph ι) : Prop where
  link : ∀ i, Link L h r s H n E (X i) (Y i)
  far : ∀ i w, i ≠ w → ¬ G.Adj i w → 5*r < torusNorm L (Y w-Y i)
  start : ∀ i w, G.Adj i w → b ≤ torusNorm L (X w-X i)
  stop : ∀ i w, G.Adj i w → b ≤ torusNorm L (Y w-Y i)
  count : ∀ i, ((G.neighborFinset i).card:ℝ) ≤ D

lemma Loose.between (f : Loose ha v C R L h r s A H b q D)
    (e : Family L h r s H b D (k+1) E X Y G) (l : ℕ) (i w : ι) (hi : G.Adj i w) :
    (system f.meas L f.step l (k+1) j).contact
      (kernels ha v L h r l E X Y i) (kernels ha v L h r l E X Y w) ≤ ENNReal.ofReal (price q D) := by
  letI := f.probability (e.link w) l
  have hl := f.large
  have hs := f.small
  rw [total ha] at hl hs
  exact (Inward.loss f.meas f.guard f.step f.fine (inflation_pos _ _ _ _).le hl f.sep
    (e.start i w hi) (e.stop i w hi) (f.smooth (e.link i) l) (f.smooth (e.link w) l) l).trans
      (ENNReal.ofReal_le_ofReal hs)

end Bulk.Cabin

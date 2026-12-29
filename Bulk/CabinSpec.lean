module

public import Bulk.CabinLump

/-! # Admissible terminal pairs and normalized one-string kernels -/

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


structure Fit (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (C R L h r s A H : ℝ) : Prop where
  meas : Measurable v
  guard : Guard v C R
  step : 0 < h
  fine : h ≤ 1
  large : 2*√(1+duration h a) < L
  reach : R ≤ r
  span : ((k+1:ℕ):ℝ)/√(duration h j) ≤ A
  ratio : s*√(duration h a) ≤ r
  wall : ∃ D : ℝ, 0 ≤ D ∧ Canal.rate D ≤ portion s ∧ r = D*√(duration h a)

structure Link (L h r s H : ℝ) (n : ℕ) (E : Paths m j) (x y : Space) : Prop where
  near : torusNorm L (y-x) ≤ s*√(n*duration h j)
  start : hazard L h r n x E ≤ H
  stop : hazard L h r n y E ≤ H

def kernel (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r : ℝ) (l : ℕ)
    (E : Paths m j) (x y : Space) :=
  (lump ha v L h r l E x y)⁻¹ •
    (room ha L h r x y).withDensity fun P => fac (-cost v L h l E P)

variable (f : Fit ha v C R L h r s A H) (e : Link L h r s H (k+1) E x y)

include f in
lemma Fit.box : 2*√(duration h a) < L :=
  lt_of_le_of_lt (by gcongr;linarith) f.large

include f e in
lemma Fit.bound (l : ℕ) :
    ENNReal.ofReal (reward s C A H*crest (duration h a)) ≤ lump ha v L h r l E x y := by
  obtain ⟨D,hd,hd',he⟩ := f.wall
  have he' := e.near
  rw [← total ha] at he'
  exact lump_lower ha f.meas f.guard f.step f.box f.reach f.span hd hd' he
    (he'.trans f.ratio) he' e.start e.stop l

include f e in
lemma Fit.pos (l : ℕ) : 0 < lump ha v L h r l E x y :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.mpr
    (mul_pos (reward_pos ..) (crest_pos (duration_pos f.step _)))) (f.bound e l)

include f in
lemma Fit.fin (l : ℕ) (E : Paths m j) (x y : Space) : lump ha v L h r l E x y ≠ ∞ :=
  ne_of_lt ((lump_upper ha v f.step f.box r l E x y).trans_lt ENNReal.ofReal_lt_top)

include f e in
lemma Fit.probability (l : ℕ) : IsProbabilityMeasure (kernel ha v L h r l E x y) := by
  constructor
  rw [kernel,Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel (f.pos e l).ne' (f.fin l E x y)

end Bulk.Cabin

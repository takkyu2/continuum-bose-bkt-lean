module

public import Bulk.TwistModel
public import Bulk.Cycles

/-! # Joint conclusions in a single finite box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk

open MeasureTheory
open scoped ENNReal
open BoseGas2D.Gas (orbit)

def orderBounds (v : Space → ℝ≥0∞) (ρ L T : ℝ) (n : ℕ) (a d c : ℝ) : Prop :=
  0 < (partitionFunction v L T (n+1) 0).re ∧ a ≤ superfluidFraction v L T (n+1) ∧
  (∀ x y, (densityMatrix v L T n x y).im = 0 ∧ d * ρ ≤ (densityMatrix v L T n x y).re ∧
    (densityMatrix v L T n x y).re ≤ (n+1:ℝ)/L^3) ∧
  d/((2:ℕ):ℝ) * (n+1:ℝ) ≤ spatialMoment v L T n 0 ∧ spatialMoment v L T n 0 ≤ (n+1:ℝ) ∧
  c^2/((2:ℕ):ℝ) ≤ pairProbability v L T n ∧
  c ≤ tagMean v L T n (fun k => if c*(n+1) ≤ (k:ℝ) then 1 else 0) ∧
  c ≤ boseMean v L T (n+1) (fun π _ => if ∃ i, c*(n+1) ≤ ((orbit π i).card:ℝ) then 1 else 0)

def twistBounds (v : Space → ℝ≥0∞) (ρ L T : ℝ) (n : ℕ) (a : ℝ) : Prop :=
  ∀ z, a/((2:ℕ):ℝ) * ‖z‖^2 ≤ stiffness v L T (n+1) z ∧
    ∀ θ, (∀ i, |θ * z i| ≤ Real.pi) →
    a * ρ * L * ‖z‖ ^ 2 * θ ^ 2 ≤
      -T * Real.log ((twistedZ v L T (n+1) z θ).re / (partitionFunction v L T (n+1) 0).re)

end Bulk

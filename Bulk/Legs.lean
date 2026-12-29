-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.Model
public import BoseGas2D.Gas.LoopDefs

/-!
# Paths on a time grid

One period of imaginary time is divided into `j + 1` steps of length `h`. A leg is the list
`w 0, …, w j` of the positions of a particle at the beginnings of the steps. The first position of the
next leg follows after `w j`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

open BoseGas2D.Gas

namespace Bulk

/-- The heat kernel of the torus of side `L` as a periodic function on the covering space. -/
def periodicHeat (L t : ℝ) (z : Space) : ℝ := ∑' u : Fin 3 → ℤ, heat t (z + period L u)

/-- The position after `w k`, which is the start of the next leg `w'` after the last step. -/
def nextPoint {j : ℕ} (w w' : Fin (j + 1) → Space) (k : Fin (j + 1)) : Space :=
  if h : (k : ℕ) < j then w ⟨k + 1, by omega⟩ else w' 0

/-- The weight of the leg `w` followed by `w'`, with the step density `q`. -/
def legKernel (q : Space → ℝ) {j : ℕ} (w w' : Fin (j + 1) → Space) : ℝ≥0∞ :=
  ∏ k, ENNReal.ofReal (q (nextPoint w w' k - w k))

/-- The interaction energy of two legs, summed over the time grid. -/
def legEnergy (v : Space → ℝ≥0∞) (L h : ℝ) (m : ℕ) {j : ℕ} (w w' : Fin (j + 1) → Space) : ℝ :=
  h * ∑ k, (min (pairValue v L (w k - w' k)) m).toReal

/-- Legs on the torus: all positions lie in the cell. -/
def cellLegs (L : ℝ) (j : ℕ) : Measure (Fin (j + 1) → Space) :=
  Measure.pi fun _ => volume.restrict (cell L)

/-- Legs in the covering space that start in the cell. -/
def planeLegs (L : ℝ) (j : ℕ) : Measure (Fin (j + 1) → Space) :=
  Measure.pi fun k => if k = 0 then volume.restrict (cell L) else volume

/-- Legs in the covering space that start at the point `x`. -/
def startLegs (x : Space) (j : ℕ) : Measure (Fin (j + 1) → Space) :=
  Measure.pi fun k => if k = 0 then Measure.dirac x else volume

/-- The weight of a leg in the covering space whose end is the lift by `L u` of the start of the next leg. -/
def liftKernel (L h : ℝ) {j : ℕ} (u : Fin 3 → ℤ) (w w' : Fin (j + 1) → Space) : ℝ≥0∞ :=
  legKernel (heat h) w fun k => w' k + period L u

/-- The weight of a last leg that ends at a lift of the point `y`. -/
def endWeight (L h : ℝ) (y : Space) {j : ℕ} (w : Fin (j + 1) → Space) : ℝ≥0∞ :=
  ∑' u, liftKernel L h u w fun _ => y

end Bulk

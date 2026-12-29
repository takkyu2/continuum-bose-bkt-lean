-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.Legs
import Bulk.LegsBasic

/-!
# The canonical partition function on the time grid
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

open BoseGas2D.Gas

namespace Bulk

/-- The partition function of `n` particles on the torus of side `L` at temperature `T`, with
`j + 1` time steps and the potential truncated at height `m`. -/
def torusPart (v : Space → ℝ≥0∞) (L T : ℝ) (m j n : ℕ) : ℝ≥0∞ :=
  part (cellLegs L j) (legKernel (periodicHeat L (1 / T / (j + 1))))
    (legEnergy v L (1 / T / (j + 1)) m) n

theorem measurable_periodicHeat (L : ℝ) {h : ℝ} (hh : 0 ≤ h) : Measurable (periodicHeat L h) := by
  have heq : periodicHeat L h =
      fun z => (∑' u : Fin 3 → ℤ, ENNReal.ofReal (heat h (z + period L u))).toReal := by
    funext z
    rw [ENNReal.tsum_toReal_eq fun u => ENNReal.ofReal_ne_top]
    exact tsum_congr fun u => (ENNReal.toReal_ofReal (heat_nonneg hh _)).symm
  rw [heq]
  refine Measurable.ennreal_toReal (Measurable.tsum fun u => ?_)
  exact ENNReal.measurable_ofReal.comp ((measurable_heat h).comp (measurable_id.add_const _))

end Bulk

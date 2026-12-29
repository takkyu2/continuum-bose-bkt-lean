-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the high-density unit disk project on Lean 4.36.0.
module

public import BoseGas2D.Gas.LowDefs

public import Gas.Continuum

public section

namespace BoseGas2D.Gas.FieldBound

variable [ThermalWindow]

theorem lt_log_inv {ρ c : ℝ} (hρ : 0 < ρ) (h : 1 / ρ < Real.exp (-c)) : c < 256 * ρ :=
  Disk.scale_large hρ h

theorem low_facts {ρ T : ℝ} (hρ : 0 < ρ) (h : 1 / ρ < 1 / (energyUnit * 1)) (hT : IsLow ρ T) :
    0 < energyScale ρ ∧ T ≤ energyScale ρ ∧ energyScale ρ ≤ ρ := by
  simpa using Disk.scale_facts (le_refl 1) hρ h hT

end BoseGas2D.Gas.FieldBound

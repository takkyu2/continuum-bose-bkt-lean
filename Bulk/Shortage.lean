-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.Matter

public import Bulk.LocalRequirement
public import Bulk.LowDefs
import Bulk.FieldBound
import Bulk.Removal
import Bulk.ShortageMain

/-!
# A shortage of particles is unlikely
-/

public section

open scoped ENNReal

namespace Bulk

variable [ThermalWindow] [Regime]

/-- **Shortage.** A repulsive field on the central parts of a set of boxes raises the free energy by at
least the order `u` times the mean number of particles in these boxes. -/
theorem exists_shortage_bound :
    ∃ Λ c K ρ₁ : ℝ, 0 < Λ ∧ 0 < c ∧ 1 ≤ K ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → 1 / ρ < ρ₁ → IsLow ρ T → ∀ (L : ℝ) (m n k : ℕ) (B : Finset (Fin 3 → ZMod k)), 1 ≤ L → ∀ gas : Matter ρ m,
        ρ * L ^ 3 / 2 ≤ n → (n : ℝ) ≤ 2 * ρ * L ^ 3 → 0 < k → K ≤ (L / k) ^ 2 * energyScale ρ →
          L / k ≤ L / 16 → B.Nonempty →
            fieldTrace gas.core L T m n (fun X => -(Λ * energyScale ρ * coreCount L k B X)) ≤
              Real.exp (-c * energyScale ρ / T * (ρ * B.card * (L / k) ^ 3)) *
                fieldTrace gas.core L T m n 0 :=
  Shortage.main

end Bulk

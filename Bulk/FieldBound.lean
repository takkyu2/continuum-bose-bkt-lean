-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.Matter

public import Bulk.LocalRequirement
public import Bulk.LowDefs
import Bulk.TrialBasic
import Bulk.Colouring
import Bulk.Continuum
import Bulk.IdealRegion
import Bulk.FieldBoundScale
import Bulk.FieldBoundIterate

/-!
# The effect of a field on the partition function
-/

public section

open scoped ENNReal

namespace Bulk

variable [ThermalWindow]

open FieldBound in
/-- **Field bound.** An attractive field of the order `u` on a set of boxes changes the free energy by
at most the order `u` times the mean number of particles there. -/
theorem exists_field_bound [Regime] (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hcap : Λ ≤ Local.fieldCap ThermalWindow.upper) :
    ∃ C K ρ₁ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → 1 / ρ < ρ₁ → IsLow ρ T → ∀ (L : ℝ) (m n k : ℕ) (B : Finset (Fin 3 → ZMod k)), 1 ≤ L → ∀ gas : Matter ρ m,
        (n : ℝ) ≤ 4 * ρ * L ^ 3 → 0 < k → K ≤ (L / k) ^ 2 * energyScale ρ → B.Nonempty →
          fieldTrace gas.core L T m n (fun X => Λ * energyScale ρ * boxCount L k B X) ≤
            Real.exp (C * energyScale ρ / T * (ρ * B.card * (L / k) ^ 3)) *
              fieldTrace gas.core L T m n 0 := by
  have hunit := energyUnit_pos
  obtain ⟨K, hK1, h⟩ := exists_general_bound
  obtain ⟨C, ρ₁, hC, hρ₁, h⟩ := h Λ hΛ hcap
  refine ⟨C, K, min (1 / (energyUnit * 1)) ρ₁, hC, hK1, by positivity, fun ρ T hρ hρ1 hT => ?_⟩
  obtain ⟨hu, -, -⟩ := low_facts hρ (hρ1.trans_le (min_le_left _ _)) hT
  have h := h ρ T hρ (hρ1.trans_le (min_le_right _ _)) hT
  intro L m n k B hL hm hn hk hK hB
  have : NeZero k := ⟨hk.ne'⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have hw : 0 ≤ Λ * energyScale ρ := by positivity
  have h1 := h L m n k B (fun i X => Λ * energyScale ρ * boxCount L k B X) hL hm hn hK hB
    (fun i => isPotential_const_mul (isPotential_boxCount hL0 k B i) _)
    (fun i e X _ hX => mul_le_mul_of_nonneg_left (by exact_mod_cast boxCount_local L B e X hX) hw)
    (fun i f hf => boxCount_form hL0 hw m k B i hf)
  rwa [← mul_assoc, ← mul_div_assoc] at h1

end Bulk

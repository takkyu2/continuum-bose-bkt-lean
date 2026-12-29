module

public import Bulk.Matter
public import Bulk.DenseInsertion

/-! # Insertion with constants independent of the regime -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Matter

open MeasureTheory Classical
open scoped ENNReal

variable [ThermalWindow]

variable [Regime]
theorem insert :
    ∃ C : ℝ, 0 < C ∧ C = 1 ∧ ∀ ε, 0 < ε → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧
      ∀ ρ T, 0 < ρ → 1 / ρ < ρ₁ → IsLow ρ T → ∀ (L : ℝ) (m n : ℕ) (x : Matter ρ m), 1 ≤ L → (n : ℝ) ≤ 8 * ρ * L ^ 3 → ∀ i ≤ n,
        fieldTrace x.core L T m (n - i) 0 ≤
          Real.exp (C * energyScale ρ / T * i + ε * energyScale ρ / T * ρ) *
            fieldTrace x.core L T m n 0 := by
  refine ⟨1, one_pos, rfl, fun ε hε => ?_⟩
  obtain ⟨ρ₀,hρ₀,h⟩ := Dense.insertion ε hε
  refine ⟨ρ₀,hρ₀,fun ρ T hρ hρ' hT => ?_⟩
  intro L m n x hL
  simp only [one_mul]
  exact h ρ T hρ hρ' hT L m n x.core hL (x.rep hρ) (x.total hρ)

end Bulk.Matter

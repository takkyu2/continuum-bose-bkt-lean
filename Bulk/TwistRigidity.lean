module

public import Bulk.LocalRequirement
public import Bulk.TwistFormula

/-! # Macroscopic free energy cost for every twist in the fundamental cube -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal



theorem rigidity_near (w : Space → ℝ≥0∞) (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (hb : ∀ x, w x ≤ 1) (hr : ∀ x, 1 < ‖x‖ → w x = 0)
    (Θ : ℝ) (hc : Local.near w Θ) :
    ∃ ρ₀ a : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := fun x => ENNReal.ofReal (1/ρ) * w x
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
        ∀ z, a/2 * ‖z‖^2 ≤ stiffness v L T (n+1) z ∧
          ∀ θ, (∀ i, |θ * z i| ≤ Real.pi) →
          a * ρ * L * ‖z‖ ^ 2 * θ ^ 2 ≤
            -T * Real.log ((twistedZ v L T (n+1) z θ).re / (partitionFunction v L T (n+1) 0).re) := by
  let P : Profile := ⟨w,hw,he,hb,hr⟩
  obtain ⟨ρ₀,a,h₀,ha,H⟩ := rigid Θ hc
  refine ⟨ρ₀,a,h₀,ha,fun ρ hρ T hT => ?_⟩
  obtain ⟨L₀,hL₀,h⟩ := H ρ hρ T hT
  have hv := Soft.repulsive (one_pos.trans_le (h₀.trans hρ))
  exact ⟨L₀,hL₀,fun n L hl hn hn' z =>
    ⟨lower hv (hL₀.trans_le hl) hT.1 n z ha hn' (h n L hl hn hn' z),h n L hl hn hn' z⟩⟩

theorem rigidity (w : Space → ℝ≥0∞) (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (hb : ∀ x, w x ≤ 1) (hc : ∀ r : ℝ, 0 < r → 0 < volume {x : Space | ‖x‖ < r ∧ 0 < w x})
    (hr : ∀ x, 1 < ‖x‖ → w x = 0)
    (Θ : ℝ) :
    ∃ ρ₀ a : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := fun x => ENNReal.ofReal (1/ρ) * w x
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
        ∀ z, a/2 * ‖z‖^2 ≤ stiffness v L T (n+1) z ∧
          ∀ θ, (∀ i, |θ * z i| ≤ Real.pi) →
          a * ρ * L * ‖z‖ ^ 2 * θ ^ 2 ≤
            -T * Real.log ((twistedZ v L T (n+1) z θ).re / (partitionFunction v L T (n+1) 0).re) :=
  rigidity_near w hw he hb hr Θ (Local.at_origin hc Θ)

end Bulk.Vector

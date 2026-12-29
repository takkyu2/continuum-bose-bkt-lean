module

public import Bulk.Condensate

/-! # A unit ball with two caps removed -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Bulk

theorem clipped_measurable : Measurable clipped := by
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurableSet_le measurable_norm measurable_const).inter
    (measurableSet_le (show Measurable (fun x : Space => |x 0|) by fun_prop) measurable_const)

theorem clipped_even (x : Space) : clipped (-x) = clipped x := by
  simp [clipped]

theorem clipped_small (x : Space) : clipped x ≤ 1 := by
  unfold clipped
  split <;> simp

theorem clipped_core (x : Space) (hx : ‖x‖ ≤ 9/10) : clipped x = 1 := by
  have h : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le _ _
  exact ite_eq_left ⟨by linarith, (Real.norm_eq_abs _).symm.trans_le (h.trans hx)⟩

theorem clipped_range (x : Space) (hx : 1 < ‖x‖) : clipped x = 0 :=
  ite_eq_right fun h => hx.not_ge h.1

theorem clipped_nonradial :
    ∃ x y : Space, ‖x‖ = ‖y‖ ∧ clipped x = 0 ∧ clipped y = 1 := by
  refine ⟨EuclideanSpace.single 0 1,EuclideanSpace.single 1 1,?_⟩
  norm_num [clipped]

theorem clipped_order (Θ : ℝ) :
    ∃ ρ₀ a d : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < d ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := clippedCore ρ
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
        0 < (partitionFunction v L T (n+1) 0).re ∧ a ≤ superfluidFraction v L T (n+1) ∧
        (∀ x y, (densityMatrix v L T n x y).im = 0 ∧ d * ρ ≤ (densityMatrix v L T n x y).re ∧
          (densityMatrix v L T n x y).re ≤ (n+1:ℝ)/L^3) ∧
        d/2 * (n+1:ℝ) ≤ spatialMoment v L T n 0 ∧ spatialMoment v L T n 0 ≤ (n+1:ℝ) :=
  high_density clipped clipped_measurable clipped_even clipped_small (Local.of_core clipped_core) clipped_range Θ

end Bulk

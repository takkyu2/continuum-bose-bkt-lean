module

public import Bulk.Critical
public import Bulk.HighTemperature

/-! # The normal side down to any fixed excess over the ideal temperature -/

@[expose] public section
noncomputable section
open scoped ENNReal
namespace Bulk

variable {v : Space → ℝ≥0∞}

lemma ideal_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < idealTemperature ρ :=
  Real.rpow_pos_of_pos (div_pos hρ critical_pos) _

lemma ideal_scale {ρ : ℝ} (hρ : 0 < ρ) : thermal (idealTemperature ρ) = ρ / critical := by
  rw [thermal,idealTemperature,← Real.rpow_mul (div_pos hρ critical_pos).le]
  norm_num

lemma below_capacity {ε ρ T : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (h : (1+ε)*idealTemperature ρ ≤ T) :
    (1+ε)*ρ ≤ critical / Real.sqrt (1+ε) * thermal T := by
  have hi := ideal_pos hρ
  have hc := critical_pos
  have hε' : 0 < 1+ε := by positivity
  calc
    _ = critical / Real.sqrt (1+ε) * thermal ((1+ε)*idealTemperature ρ) := by
      have e : thermal ((1+ε)*idealTemperature ρ) =
          thermal (1+ε) * thermal (idealTemperature ρ) := Real.mul_rpow hε'.le hi.le
      rw [e,ideal_scale hρ,← thermal_time hε']
      have hx := thermal_pos hε'
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h
      (by norm_num : (0:ℝ) ≤ 3/2)) (by positivity)

/-- The same δ works for every temperature above the stated curve.
The constants in the exponential estimates can depend on ρ and T. -/
theorem near_ideal (hv : IsRepulsive v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ T : ℝ, 0 < ρ → ρ < δ → (1+ε)*idealTemperature ρ ≤ T →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (L : ℝ), max 1 (Real.sqrt (1/T)) ≤ L → ((n + 1 : ℕ) : ℝ) ≤ (1+ε) * ρ * L ^ 3 →
        0 < (partitionFunction v L T (n + 1) 0).re ∧
        0 ≤ superfluidFraction v L T (n + 1) ∧
        superfluidFraction v L T (n + 1) ≤ C * Real.exp (-c * L) ∧
        ∀ x z : Space, (densityMatrix v L T n x (x + z)).im = 0 ∧
          0 ≤ (densityMatrix v L T n x (x + z)).re ∧
          (densityMatrix v L T n x (x + z)).re ≤ C * Real.exp (-c * torusNorm L z) := by
  have hR : 0 < 1+ε := by positivity
  have hr : 0 < critical / Real.sqrt (1+ε) := div_pos critical_pos (by positivity)
  have hs : 1 < Real.sqrt (1+ε) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hc := div_lt_self critical_pos hs
  obtain ⟨δ,hδ,h⟩ := dilute_ratio hv hr hc hR
  refine ⟨δ,hδ,fun ρ T hρ hd hT => ?_⟩
  have ht := (mul_pos hR (ideal_pos hρ)).trans_le hT
  obtain ⟨C,c,hC,hc',h'⟩ := h ρ T hρ hd ht (below_capacity hε hρ hT)
  exact high_of_ratio hv (le_max_left _ _) ht hC hc' h'

end Bulk

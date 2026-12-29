module

public import BoseGas2D.Gas.GridLower
public import Gas.Rates

/-! # A number of coins proportional to density at polynomially small erasure rate -/

@[expose] public section
noncomputable section

open Filter
namespace BoseGas2D.Gas

variable [ThermalWindow]

open Rates

theorem half_power (b : ℕ) : (1/2 : ℝ)^b = Real.exp (-(Real.log 2*b)) := by
  rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]

theorem scaled_cut {M : ℕ} {R : ℝ} (hM : 1 ≤ M) (hR : 0 < R) :
    ∃ D ξ : ℝ, 0 < D ∧ 0 < ξ ∧ ∀ k₀ : ℕ, ∃ L₁ : ℝ, 0 < L₁ ∧
      ∀ᶠ b : ℕ in atTop, ∀ ρ T, 0 < ρ →
      (b : ℝ) / ρ < ξ → IsLow ρ T →
      ∀ (L : ℝ) (m n : ℕ), L₁ ≤ L → 1 ≤ m → ρ * L ^ 2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 2 →
        ∃ p₀ : ℕ, ∀ p ≥ p₀,
          GridLower.Available (disk ρ) ρ L T m (2^p - 1) n M b k₀ (step b ^ 12)
            (step b ^ 24) R D := by
  obtain ⟨D,ξ,A,a,hD,hξ,hA,ha,h⟩ :=
    calibrated_cut hM one_pos zero_le_one (by norm_num : (0:ℝ) < 1/128) hR
  refine ⟨D,min 1 ξ,hD,by positivity,fun k₀ => ?_⟩
  obtain ⟨L₁,hL₁,h⟩ := h k₀
  refine ⟨L₁,hL₁,?_⟩
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℕ),positive,vanishes (by decide : 0 < 12)
    (by norm_num : (0:ℝ) < 1/2),exponential h2 (by norm_num : (0:ℝ)<3) 12,
    exponential one_pos (by norm_num : (0:ℝ)<12) 24,
    exponential h2 (by norm_num : (0:ℝ)<4) 24, exponential ha (by positivity : 0<4*A) 24]
    with b hb hp hp1 he hX hw he'
  intro ρ T hρ hξ' hT
  have hle : (b:ℝ) ≤ ρ := by simpa using ((div_lt_iff₀ hρ).mp (hξ'.trans_le (min_le_left _ _))).le
  refine h b hb _ _ (pow_pos hp 12) (by linarith) ?_ (by linarith) (.inr ⟨le_rfl,?_⟩)
    ρ T hρ (hξ'.trans_le (min_le_right _ _)) hT ?_
  · calc (1/3:ℝ) ^ (M*b) ≤ (1/2:ℝ) ^ (M*b) := by gcongr <;> norm_num
      _ ≤ (1/2:ℝ) ^ b := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left _ hM)
      _ ≤ _ := by rw [half_power]; linarith
  · rw [half_power]; linarith
  · have hsmall : Real.exp (-(a*ρ)) ≤ Real.exp (-(a*b)) := by gcongr
    linarith [mul_le_mul_of_nonneg_left hsmall hA.le]

end BoseGas2D.Gas

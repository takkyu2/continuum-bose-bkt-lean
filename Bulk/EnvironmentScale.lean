-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.ArmDefs
import Bulk.Continuum

/-!
# The scales in the proof of Lemma 7.4

Elementary inequalities between the density, the side of the boxes and the length of the arms.
-/

public section

open MeasureTheory Set Filter Topology

namespace Bulk.Environment

variable [ThermalWindow]

/-- The length parameter `D` of long arms. -/
theorem exists_long_constant {κ κ₁ C₁ C g₀ a₀ : ℝ} (hκ : 0 < κ) (hκ₁ : 0 < κ₁) (ha₀ : 0 < a₀) :
    ∃ D : ℝ, 0 < D ∧ g₀ ≤ κ₁ * D ^ 2 - C₁ ∧ 1 ≤ κ * (κ₁ * D ^ 2 - C₁) ∧
      C * Real.exp (-κ * (κ₁ * D ^ 2 - C₁)) ≤ a₀ / 2 := by
  have h1 : Tendsto (fun D : ℝ => κ₁ * D ^ 2 - C₁) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hκ₁)
  have h2 : Tendsto (fun D : ℝ => κ * (κ₁ * D ^ 2 - C₁)) atTop atTop := h1.const_mul_atTop hκ
  have h3 : Tendsto (fun D : ℝ => C * Real.exp (-(κ * (κ₁ * D ^ 2 - C₁)))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul C
  obtain ⟨D, h4, h5, h6, h7⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((h1.eventually_ge_atTop g₀).and
    ((h2.eventually_ge_atTop 1).and (h3.eventually_le_const (half_pos ha₀))))).exists
  exact ⟨D, h4, h5, h6, by rwa [neg_mul]⟩

/-- The large number of particles per cell makes the tail of long visits small. -/
theorem exists_large {a₀ q' : ℝ} (ha₀ : 0 < a₀) (hq' : 0 < q') :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ, 0 < ρ → 1 / ρ < ρ₁ → Real.exp 8 ≤ 256 * ρ ∧
      2 * Real.exp (-(a₀ / 2 * (256 * ρ))) ≤ q' := by
  have h2 : Tendsto (fun l : ℝ => 2 * Real.exp (-(a₀ / 2 * l))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (half_pos ha₀))).const_mul 2
  obtain ⟨l, hl⟩ := eventually_atTop.1 ((eventually_ge_atTop (Real.exp 8)).and
    (h2.eventually_le_const hq'))
  exact ⟨Real.exp (-l), Real.exp_pos _, fun ρ hρ h => hl _ (Soft.scale_large hρ h).le⟩

section Scale

variable {ρ L K B δ : ℝ} {k : ℕ}

theorem mean_lower (hL : 0 < L) (hρ : 0 < ρ) (hK : 256 * energyUnit ≤ K) (hs : IsScale ρ L K B k δ) :
    256 * ρ ≤ ρ * (L / k) ^ 3 := by
  have h := hK.trans hs.side_lower
  have hk : (0:ℝ) < k := by exact_mod_cast hs.pos
  have ha : 1 ≤ L/k := by nlinarith [side_large h, div_pos hL hk]
  rw [mul_comm 256]
  exact mul_le_mul_of_nonneg_left ((side_large h).trans
    (pow_le_pow_right₀ ha (by decide : 2 ≤ 3))) hρ.le

theorem time_mul_energy_le (hB : 0 < B) (hKB : 8 * K ≤ B)
    (hs : IsScale ρ L K B k δ) : δ * energyScale ρ ≤ 1 := by
  have hu : 0 < energyScale ρ := energyUnit_pos
  calc δ * energyScale ρ ≤ 2 * (L / k) ^ 2 / B * energyScale ρ := by
        gcongr
        exact hs.time_upper
    _ = 2 * ((L / k) ^ 2 * energyScale ρ) / B := by ring
    _ ≤ 2 * (4 * K) / B := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs.side_upper zero_le_two) hB.le
    _ ≤ 1 := by
        rw [div_le_one hB]
        linarith

end Scale

/-- A time of the order `1/u` in the dyadic scale. -/
theorem exists_long_time {ρ T : ℝ} (hρ : 0 < ρ) (hT : IsLow ρ T) (hl : Real.exp 8 ≤ (256 * ρ))
    {q₀ : ℕ} (hδ : 1 / T / 2 ^ q₀ * energyScale ρ ≤ 1) :
    ∃ q' : ℕ, 3 ≤ q' ∧ q' ≤ q₀ ∧ 1 ≤ 1 / T / 2 ^ q' * energyScale ρ ∧
      1 / T / 2 ^ q' * energyScale ρ ≤ 2 := by
  have hT0 := hT.1
  have hx : 8 ≤ 1 / T * energyScale ρ := by
    rw [one_div_mul_eq_div, le_div_iff₀ hT0, energyScale]
    linarith [hT.2]
  obtain ⟨q', h1, h2⟩ := exists_nat_pow_near (by linarith : 1 ≤ 1 / T * energyScale ρ) one_lt_two
  have h2q : ∀ q : ℕ, 1 / T / 2 ^ q * energyScale ρ = 1 / T * energyScale ρ / 2 ^ q := fun q => by ring
  rw [h2q, div_le_one (by positivity)] at hδ
  refine ⟨q', ?_, ?_, ?_, ?_⟩
  · have h3 : (2 : ℝ) ^ 3 < 2 ^ (q' + 1) := by
      refine lt_of_le_of_lt ?_ h2
      linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
    have := (pow_lt_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 h3
    omega
  · exact (pow_le_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 (h1.trans hδ)
  · rw [h2q, one_le_div (by positivity)]
    exact h1
  · rw [h2q, div_le_iff₀ (by positivity)]
    rw [pow_succ] at h2
    linarith

theorem mul_time_le {ρ L K B δ κ y : ℝ} {k : ℕ} (hκ : 0 < κ) (hB : 0 < B) (hs : IsScale ρ L K B k δ)
    (hy : 0 ≤ y) (hyB : 2 * y / κ ≤ B) : y * δ ≤ κ * (L / k) ^ 2 := by
  rw [div_le_iff₀ hκ] at hyB
  calc y * δ ≤ y * (2 * (L / k) ^ 2 / B) := mul_le_mul_of_nonneg_left hs.time_upper hy
    _ = 2 * y * (L / k) ^ 2 / B := by ring
    _ ≤ B * κ * (L / k) ^ 2 / B := by gcongr
    _ = κ * (L / k) ^ 2 := by field_simp

/-- The bound for the long visitors. -/
theorem long_number {a₀ μ l C E q' : ℝ} (ha₀ : 0 < a₀) (hμ : 0 ≤ μ) (hl : l ≤ μ) (hC : C * E ≤ a₀ / 2 / 2)
    (hq' : 2 * Real.exp (-(a₀ / 2 * l)) ≤ q') :
    2 * Real.exp (-(1 * (a₀ * μ)) + (C * E + a₀ / 4) * μ) ≤ q' := by
  refine le_trans ?_ hq'
  have h1 := mul_le_mul_of_nonneg_left hC hμ
  have h2 := mul_le_mul_of_nonneg_left hl (half_pos ha₀).le
  gcongr
  linarith

/-- The steps of the time grid. -/
theorem steps_mul {T : ℝ} {p q₀ j' : ℕ} (hqp : q₀ ≤ p) (hj' : j' + 1 = 2 ^ (p - q₀)) :
    ((j' + 1 : ℕ) : ℝ) * (1 / T / 2 ^ p) = 1 / T / 2 ^ q₀ := by
  have h2 : (2 : ℝ) ^ p = 2 ^ q₀ * 2 ^ (p - q₀) := by rw [← pow_add, Nat.add_sub_cancel' hqp]
  rw [hj', h2]
  push_cast
  field_simp

theorem step_le_one {T : ℝ} {p p₀ : ℕ} (hp₀ : 1 / T < 2 ^ p₀) (hp : p₀ ≤ p) : 1 / T / 2 ^ p ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact hp₀.le.trans (pow_le_pow_right₀ one_le_two hp)

end Bulk.Environment

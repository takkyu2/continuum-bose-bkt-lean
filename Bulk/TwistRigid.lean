module

public import Bulk.LocalRequirement
public import Bulk.TwistCube

/-! # A volume-uniform lower bound at every angle for dense repulsive cores -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal

variable [Profile]

theorem rigid (Θ : ℝ) (hnr : Local.near Profile.shape Θ) :
    ∃ ρ₀ a : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ : ℝ, 0 < L₀ ∧
        ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L ^ 3 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 3 →
        ∀ (z : Space) (θ : ℝ), (∀ i, |θ * z i| ≤ Real.pi) →
          a * ρ * L * ‖z‖ ^ 2 * θ ^ 2 ≤
            -T * Real.log ((twistedZ (softCore ρ) L T (n+1) z θ).re / (partitionFunction (softCore ρ) L T (n+1) 0).re) := by
  letI : ThermalWindow := ⟨Θ⟩
  letI : Local.Access := ⟨hnr⟩
  obtain ⟨D,ξ,hD,hξ,h⟩ := one_direction
  have hπ := Real.pi_pos
  refine ⟨1+4/ξ, ξ/(2304*D*Real.pi^2), le_add_of_nonneg_right (by positivity), by positivity,
    fun ρ hρ₀ T ht => ?_⟩
  have hρ1 : 1 ≤ ρ := le_trans (le_add_of_nonneg_right (by positivity)) hρ₀
  have hρ : 0 < ρ := one_pos.trans_le hρ1
  have hρ4 : 4 < ξ * ρ := by rw [mul_comm, ← div_lt_iff₀ hξ]; linarith
  let b : ℕ := ⌊ξ * ρ / 2⌋₊
  have hb' : ξ * ρ / 4 ≤ (b : ℝ) := by
    have hfloor : ξ * ρ / 2 < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hb : 1 ≤ b := by
    have : 1 ≤ (b : ℝ) := by linarith
    exact_mod_cast this
  have hB : (b : ℝ) / ρ < ξ := by
    rw [div_lt_iff₀ hρ]
    have : (b : ℝ) ≤ ξ * ρ / 2 := Nat.floor_le (by positivity)
    linarith
  have hT := ht.1
  obtain ⟨L₀,hL₀,H⟩ := h b hb ρ T hρ hB (low_of_le hT ht.2)
  refine ⟨L₀,hL₀,fun n L hl hn hn' z θ hz => ?_⟩
  obtain ⟨w,a,hw,hw',he⟩ := choose_axis z θ hz
  have hL := hL₀.trans_le hl
  have hv := Soft.repulsive hρ
  have hp := Tag.partition_pos hv hL hT (n+1)
  have he' := H L n hl hn hn' w a hw
  rw [← he] at he'
  have hx := Real.log_le_log (div_pos (all_angles hv hL hT (n+1) z θ).1 hp)
    ((div_le_iff₀ hp).mpr he')
  rw [Real.log_exp] at hx
  refine le_trans ?_ (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hT.le))
  calc _ = ξ * ρ * L / (2304*D*Real.pi^2) * (‖z‖^2*θ^2) := by ring
    _ ≤ ξ * ρ * L / (2304*D*Real.pi^2) * (12 * Real.pi ^ 2 * (w a)^2) :=
      mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = (ξ * ρ / 4) * (L/(3*D)*(w a)^2/16) := by field_simp; ring
    _ ≤ b * (L/(3*D)*(w a)^2/16) := mul_le_mul_of_nonneg_right hb' (by positivity)
    _ = _ := by field_simp

end Bulk.Vector

module

public import Bulk.GapSuppress
public import Bulk.DilateBounds
public import Bulk.TwistLower
public import Bulk.TwistCube

/-! # A volume-uniform lower bound at every angle for concentrated repulsive cores -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal


theorem narrow_rigid {C ω : ℝ} (Θ : ℝ) (hC : 0 < C) (hw : 0 < ω) :
    ∃ ρ₀ a : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ ∀ ρ ≥ ρ₀, ∀ v, Gap.Narrow v ρ C ω → ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ : ℝ, 0 < L₀ ∧
        ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L ^ 3 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 3 →
          twistBounds v ρ L T n (a/ρ) := by
  letI : ThermalWindow := ⟨Θ⟩
  obtain ⟨D,ξ,hD,hξ,h⟩ := narrow_direction hC hw
  have hπ := Real.pi_pos
  let c := 1/(576*D*Real.pi^2)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨1+2/ξ,c, le_add_of_nonneg_right (by positivity),hc,fun ρ hρ₀ v hv T ht => ?_⟩
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hρ₀
  have hB : 1 / ρ < ξ := by
    have hρ2 : 2/ξ < ρ := by linarith
    rw [div_lt_iff₀ hξ] at hρ2
    rw [div_lt_iff₀ hρ]
    linarith
  have hT := ht.1
  obtain ⟨L₀,hL₀,H⟩ := h ρ T hρ hB (low_of_le hT ht.2) v hv
  refine ⟨L₀,hL₀,fun n L hl hn hn' z => ?_⟩
  have hL := hL₀.trans_le hl
  have hmain (θ : ℝ) (hz : ∀ i, |θ*z i| ≤ Real.pi) :
      (c/ρ) * ρ * L * ‖z‖ ^ 2 * θ ^ 2 ≤
          -T * Real.log ((twistedZ v L T (n+1) z θ).re / (partitionFunction v L T (n+1) 0).re) := by
    obtain ⟨w,a,hw,hw',he⟩ := choose_axis z θ hz
    have hp := Tag.partition_pos hv.rep hL hT (n+1)
    have he' := H L n hl hn hn' w a hw
    rw [← he] at he'
    have hx := Real.log_le_log (div_pos (all_angles hv.rep hL hT (n+1) z θ).1 hp)
      ((div_le_iff₀ hp).mpr he')
    rw [Real.log_exp] at hx
    refine le_trans ?_ (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hT.le))
    calc _ = c * L * (‖z‖^2*θ^2) := by field_simp
      _ ≤ c * L * (12 * Real.pi ^ 2 * (w a)^2) := mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = _ := by unfold c; push_cast; field_simp; ring
  exact ⟨by simpa using lower hv.rep hL hT n z (div_pos hc hρ) hn' hmain,hmain⟩

end Bulk.Vector

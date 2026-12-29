module

public import Bulk.BatchDirection
public import Bulk.DilateBounds
public import Bulk.TwistLower
public import Bulk.TwistCube

/-! # Finite-volume stiffness down to arbitrarily low positive temperatures -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector

open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal
open BoseGas2D.Gas.Phase

theorem cold_rigid {C ω V : ℝ} (Θ : ℝ) (hC : 0 < C) (hw : 0 < ω) (hV : 0 < V) :
    ∃ ρ₀ a : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧
    ∀ S : ℝ, 0 < S → ∃ L₀ : ℝ, 0 < L₀ ∧
    ∀ ρ ≥ ρ₀, ∀ v, Gap.Narrow v ρ C ω →
      (∀ x, v x ≤ ENNReal.ofReal (V*ρ^2)) → ∀ T, 0 < T ∧ T ≤ Θ →
        ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L ^ 3 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 3 →
          ∀ z, a/2 * ‖z‖ ^ 2 ≤ stiffness v L T (n+1) z ∧
          ∀ θ, (∀ i, |θ*z i| ≤ Real.pi) →
            min (S*L*T) (a * ρ * L * ‖z‖ ^ 2 * θ ^ 2) ≤
              -T * Real.log ((twistedZ v L T (n+1) z θ).re / (partitionFunction v L T (n+1) 0).re) := by
  let _ : ThermalWindow := ⟨Θ⟩
  obtain ⟨D,ξ,hD,hξ,h⟩ := cold_direction hC hw hV
  have hπ := Real.pi_pos
  let c := ξ/(2304*D*Real.pi^2)
  have hc : 0 < c := by unfold c;positivity
  refine ⟨1+4/ξ,c,le_add_of_nonneg_right (by positivity),hc,fun S hS => ?_⟩
  obtain ⟨L₀,hL₀,h⟩ := h S hS
  refine ⟨L₀,hL₀,fun ρ hρ₀ v hv hheight T ht => ?_⟩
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
  have H := h b hb ρ T hρ hB (low_of_le hT ht.2) v hv hheight
  intro n L hl hn hn' z
  have hL := hL₀.trans_le hl
  have hmain (θ : ℝ) (hz : ∀ i, |θ*z i| ≤ Real.pi) :
      min (S*L*T) (c * ρ * L * ‖z‖ ^ 2 * θ ^ 2) ≤
          -T * Real.log ((twistedZ v L T (n+1) z θ).re / (partitionFunction v L T (n+1) 0).re) := by
    obtain ⟨w,a,hw,hw',he⟩ := choose_axis z θ hz
    have hp := Tag.partition_pos hv.rep hL hT (n+1)
    have he' := H L n hl hn hn' w a hw
    rw [← he] at he'
    have hx := Real.log_le_log (div_pos (all_angles hv.rep hL hT (n+1) z θ).1 hp)
      ((div_le_iff₀ hp).mpr he')
    rw [Real.log_exp] at hx
    refine le_trans ?_ (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hT.le))
    rw [neg_mul_neg,mul_min_of_nonneg _ _ hT.le,mul_comm T (S*L)]
    refine min_le_min le_rfl ?_
    calc _ = ξ * ρ * L / (2304*D*Real.pi^2) * (‖z‖^2*θ^2) := by unfold c;ring
      _ ≤ ξ * ρ * L / (2304*D*Real.pi^2) * (12 * Real.pi ^ 2 * (w a)^2) :=
        mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = (ξ * ρ / 4) * (L/(3*D)*(w a)^2/16) := by field_simp; ring
      _ ≤ b * (L/(3*D)*(w a)^2/16) := mul_le_mul_of_nonneg_right hb' (by positivity)
      _ = _ := by field_simp
  exact ⟨lower_capped hv.rep hL hT n z (by positivity) hc hn' hmain,hmain⟩

end Bulk.Vector

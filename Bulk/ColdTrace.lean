module

public import Bulk.Scale

/-! # Below the inverse square of the period the zero mode controls the return -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cold

open MeasureTheory Set
open scoped ENNReal
open Bulk.LoopBounds
variable {v : Space → ℝ≥0∞} {T L : ℝ} {k : ℕ}

lemma floor_heat (hL : 0 < L) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (1/L^3) ≤ pheat L t 0 := by
  have h : 1 ≤ pheat L t 0 * ENNReal.ofReal (L^3) := by
    rw [← volume_cell hL,← setLIntegral_const,← lintegral_cell_pheat hL ht 0]
    exact lintegral_mono fun _ => pheat_le_zero hL ht _
  apply (ENNReal.mul_le_mul_iff_left (by positivity : ENNReal.ofReal (L^3) ≠ 0)
    ENNReal.ofReal_ne_top).mp
  rwa [← ENNReal.ofReal_mul (by positivity),one_div,inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]

lemma vacuum_le (hk : 1 ≤ k) : vacuum k ≤ 1 := by
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : 1 ≤ 4 * Real.pi * k :=
    one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hk1
  unfold vacuum
  exact Real.rpow_le_one_of_one_le_of_nonpos hp (by norm_num)

lemma thermal_box (hL : 0 < L) : thermal (1/L^2) = 1/L^3 := by
  have h := thermal_time (by positivity : 0 < 1/L^2)
  rw [Real.sqrt_div (by norm_num),Real.sqrt_one,Real.sqrt_sq hL.le,one_div_one_div] at h
  field_simp at h ⊢
  linarith

lemma saturated (hL : 0 < L) (hT : 0 < T) (hk : 1 ≤ k) :
    pheat L (1/T) 0 ≤ ENNReal.ofReal (traceUnit * thermal (max T (1/L^2))) ∧
    ENNReal.ofReal (vacuum k * thermal (max T (1/L^2))) ≤ pheat L (k*(1/T)) 0 := by
  rcases le_total T (1/L^2) with h|h
  · rw [max_eq_right h]
    have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
    refine ⟨(pheat_zero_anti hL (by positivity)
        (one_div_le_one_div_of_le hT h)).trans (trace_bound (by positivity) hL (by
          rw [one_div_one_div])),
      le_trans (ENNReal.ofReal_le_ofReal ?_) (floor_heat hL (by positivity))⟩
    rw [thermal_box hL]
    exact mul_le_of_le_one_left (by positivity) (vacuum_le hk)
  rw [max_eq_left h]
  refine ⟨trace_bound hT hL (by rwa [div_le_iff₀ hT,mul_comm,← div_le_iff₀ (by positivity)]),?_⟩
  rw [← bare hT]
  exact le_pheat_zero

lemma cap (hL : 1 ≤ L) (hT : 0 < T) (hk : 1 ≤ k) :
    pheat L (1/T) 0 ^ 2 * ENNReal.ofReal (strength v) ≤
      pheat L (k * (1/T)) 0 * ENNReal.ofReal (selfCost v k * thermal (max T 1)) := by
  have hL0 := one_pos.trans_le hL
  let t := max T (1/L^2)
  have ht : 0 < t := lt_max_of_lt_left hT
  have hn := strength_nn v
  have hu := traceUnit_nn
  have hp := thermal_pos ht
  have hk' := vacuum_pos hk
  have hc : thermal t ≤ thermal (max T 1) :=
    Real.rpow_le_rpow ht.le (max_le_max le_rfl ((div_le_one (by positivity)).mpr (one_le_pow₀ hL)))
      (by norm_num)
  obtain ⟨h₀,h₁⟩ := saturated hL0 hT hk
  refine le_trans (mul_le_mul_left (pow_le_pow_left₀ zero_le h₀ 2) _)
    (le_trans ?_ (mul_le_mul' h₁ (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hc (selfCost_nn _ hk)))))
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  unfold selfCost
  apply le_of_eq
  congr 1
  field_simp
  unfold t
  ring

end Bulk.Cold

module

public import Bulk.FreeInsert
public import Bulk.LowDefs

/-! # A polynomial correction to the free return of a short cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

variable {z : ℝ} {k : ℕ}

lemma bare_le (hz : 1 ≤ z) (hk : 1 ≤ k) (hkz : (k:ℝ) ≤ z) :
    1 / vacuum k ≤ 256 * z ^ 2 := by
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : 1 ≤ 4 * Real.pi * k :=
    one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hk1
  rw [vacuum,Real.rpow_neg (by positivity),one_div,inv_inv]
  calc
    _ ≤ (4*Real.pi*k)^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
    _ ≤ (4*4*z)^2 := by gcongr; linarith [Real.pi_lt_four]
    _ = _ := by ring

lemma self_le (hu : 0 < u) (hT : 0 < T) (ht : thermal T ≤ u)
    (hz : 1 ≤ z) (hk : 1 ≤ k) (hkz : (k:ℝ) ≤ z)
    (hs : strength v ≤ 16 / z^4) (hb : traceUnit^2 * 4096 * u ≤ z) :
    (k:ℝ) * selfCost v k * thermal T ≤ 1 := by
  have hz0 := one_pos.trans_le hz
  have hx := strength_nn v
  have hf := vacuum_pos hk
  have hp := thermal_pos hT
  rw [selfCost,div_eq_mul_one_div]
  calc
    _ ≤ z * (traceUnit^2 * (16/z^4) * (256*z^2))*u := by
      have := bare_le hz hk hkz
      gcongr
    _ = traceUnit^2 * 4096 * u / z := by field_simp;ring
    _ ≤ _ := (div_le_one hz0).mpr hb

end Bulk.Dense

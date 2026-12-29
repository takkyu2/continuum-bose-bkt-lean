module

public import Mathlib

/-! # Fourier inversion on the square of total twist angles -/

@[expose] public section
noncomputable section

open MeasureTheory Set Real

namespace BoseGas2D.Gas.Fourier

def axis := (volume : Measure ℝ).restrict (Ioc (-π) π)

instance : IsFiniteMeasure axis := by
  constructor
  simp [axis]

def square := axis.prod axis

instance : IsFiniteMeasure square := by unfold square; infer_instance

def area := (2*π)^2

lemma area_pos : 0 < area := by unfold area; positivity

lemma axis_vol : axis.real univ = 2*π := by
  simp [axis,Measure.real,ENNReal.toReal_ofReal (by positivity : 0 ≤ π+π),two_mul]

lemma axis_cos (k : ℤ) :
    (∫ x, Real.cos (x * k) ∂axis) = if k = 0 then 2*π else 0 := by
  by_cases hk : k = 0
  · simp [hk,axis_vol]
  rw [if_neg hk,axis,← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    intervalIntegral.integral_comp_mul_right Real.cos (by exact_mod_cast hk : (k:ℝ) ≠ 0),
    integral_cos]
  simp [neg_mul,mul_comm π (k:ℝ),Real.sin_int_mul_pi]

lemma axis_sin (k : ℤ) : (∫ x, Real.sin (x*k) ∂axis) = 0 := by
  by_cases hk : k = 0
  · simp [hk]
  rw [axis,← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    intervalIntegral.integral_comp_mul_right Real.sin (by exact_mod_cast hk : (k:ℝ) ≠ 0),
    integral_sin]
  simp [neg_mul]

def mode (w : Fin 2 → ℤ) (z : ℝ × ℝ) := z.1 * w 0 + z.2 * w 1

lemma cos_int (k : ℤ) : Integrable (fun x : ℝ => Real.cos (x*k)) axis :=
  Integrable.of_bound (by fun_prop) 1 (.of_forall fun _ => by
    rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

lemma sin_int (k : ℤ) : Integrable (fun x : ℝ => Real.sin (x*k)) axis :=
  Integrable.of_bound (by fun_prop) 1 (.of_forall fun _ => by
    rw [Real.norm_eq_abs]; exact abs_sin_le_one _)

lemma orth (w : Fin 2 → ℤ) :
    (∫ z, Real.cos (mode w z) ∂square) = if w = 0 then area else 0 := by
  simp_rw [mode,Real.cos_add]
  rw [square,integral_sub ((cos_int (w 0)).mul_prod (cos_int (w 1)))
    ((sin_int (w 0)).mul_prod (sin_int (w 1))),integral_prod_mul
    (fun x : ℝ => Real.cos (x*w 0)) (fun x : ℝ => Real.cos (x*w 1)),
    integral_prod_mul (fun x : ℝ => Real.sin (x*w 0)) (fun x : ℝ => Real.sin (x*w 1)),
    axis_cos,axis_cos,axis_sin,axis_sin]
  by_cases hw : w = 0
  · simp [hw,area,sq]
  rw [if_neg hw]
  by_cases h : w 0 = 0
  · have hh : w 1 ≠ 0 := by
      intro hh
      exact hw (by ext i; fin_cases i <;> simp [h,hh])
    simp [hh]
  simp [h]

end BoseGas2D.Gas.Fourier

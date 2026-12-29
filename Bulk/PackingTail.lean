module

public import Bulk.PackingHeat
public import Bulk.PackingBridge

/-! # The exceptional displacement probability at one end -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

def factor : ℝ := (2:ℝ)^(3/2:ℝ)*128
lemma factor_pos : 0 < factor := by unfold factor;positivity

lemma tail (ht : 0 < t) (hz : 0 < ζ) (hx : ζ/4 ≤ ‖x‖) :
    heat t x ≤ (factor * t/ζ^2)*heat (2*t) x := by
  have he : Real.exp (-‖x‖^2/(8*t)) ≤ 128*t/ζ^2 := by
    rw [neg_div,Real.exp_neg,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (‖x‖^2/(8*t)))
      (show 0 ≤ 128*t by positivity)
    refine le_trans ?_ h0
    have h1 : 128*t*(‖x‖^2/(8*t)+1) = 16*‖x‖^2 + 128*t := by field_simp; ring
    rw [h1]; nlinarith [sq_nonneg (‖x‖ - ζ/4)]
  have hk := Peierls.heat_le_shift ht 0 0 (le_refl ‖(0:Space)‖)
  simp [heat] at hk
  have he' : -‖x‖^2/(4*t) = -‖x‖^2/(8*t) + -‖x‖^2/(4*(2*t)) := by ring
  unfold heat
  rw [he',Real.exp_add]
  refine (mul_le_mul hk (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    (by positivity) (by positivity)).trans_eq ?_
  unfold factor
  ring

def far (ζ : ℝ) (a y : Space) : ℝ := if ζ/4 ≤ ‖y-a‖ then 1 else 0

lemma meas_far (ζ : ℝ) (a : Space) : Measurable (far ζ a) :=
  Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const measurable_const

lemma far_bounds (ζ : ℝ) (a y : Space) : 0 ≤ far ζ a y ∧ far ζ a y ≤ 1 := by
  unfold far;split <;> simp

lemma far_int (ζ : ℝ) (a : Space) (l : Fin j) (μ : Measure (Trace j)) [IsProbabilityMeasure μ] :
    Integrable (fun w => far ζ a (w l.succ)) μ := by
  refine (integrable_const (1:ℝ)).mono'
    (((meas_far ζ a).comp (measurable_pi_apply l.succ)).aestronglyMeasurable) ?_
  filter_upwards with w
  rw [Real.norm_eq_abs,abs_of_nonneg (far_bounds _ _ _).1]
  exact (far_bounds _ _ _).2

lemma tail_integral (ht : 0 < t) (hz : 0 < ζ) (a : Space) :
    (∫⁻ y, ENNReal.ofReal (heat t (y-a)) * ENNReal.ofReal (far ζ a y)) ≤
      ENNReal.ofReal (factor * t/ζ^2) := by
  have hf := factor_pos
  conv_rhs => rw [← mul_one (ENNReal.ofReal _),← Unfold.lintegral_heat (by positivity : 0 < 2*t),
    ← lintegral_sub_right_eq_self _ a,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  unfold far
  split
  · rename_i hy
    rw [ENNReal.ofReal_one,mul_one,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (tail ht hz hy)
  · simp

end Bulk.Packing

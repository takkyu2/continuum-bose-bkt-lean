module

public import Mathlib

/-! # A Schur bound uniform in the normalized orbital -/

public section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace BoseGas2D.Gas

theorem schur_weight {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {p : E → E → ℝ≥0∞} (hp : Measurable (Function.uncurry p)) (hs : ∀ x y, p x y = p y x)
    {B : ℝ≥0∞} (hB : ∀ x, ∫⁻ y, p x y ∂μ ≤ B)
    {ψ : E → ℂ} (hψ : Measurable ψ) (hψ1 : ∫⁻ x, ENNReal.ofReal (‖ψ x‖ ^ 2) ∂μ = 1)
    {γ : E → E → ℂ} (hγ : ∀ x y, ENNReal.ofReal ‖γ x y‖ ≤ p x y) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal ‖conj (ψ x) * γ x y * ψ y‖ ∂μ ∂μ ≤ B := by
  let w (x : E) := ENNReal.ofReal (‖ψ x‖ ^ 2)
  let f (x y : E) := w x * p x y
  have hw : Measurable w := (hψ.norm.pow_const 2).ennreal_ofReal
  have hm : Measurable (Function.uncurry f) := (hw.comp measurable_fst).mul hp
  have hf : ∫⁻ x, ∫⁻ y, f x y ∂μ ∂μ ≤ B := by
    calc _ ≤ ∫⁻ x, w x * B ∂μ := by
          refine lintegral_mono fun x => ?_
          unfold f
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (hB x) _
      _ = _ := by rw [lintegral_mul_const _ hw, show (∫⁻ x, w x ∂μ) = 1 from hψ1, one_mul]
  have hr : ∫⁻ x, ∫⁻ y, f y x ∂μ ∂μ ≤ B := by
    rw [← lintegral_lintegral_swap hm.aemeasurable]
    exact hf
  rw [← ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top,
    two_mul B, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine le_trans ?_ (add_le_add hf hr)
  have hm' : Measurable fun x => ∫⁻ y, f x y ∂μ := hm.lintegral_prod_right'
  rw [← lintegral_add_left hm']
  refine lintegral_mono fun x => ?_
  have hx : Measurable (f x) := hm.comp measurable_prodMk_left
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_add_left hx]
  refine lintegral_mono fun y => ?_
  change 2 * ENNReal.ofReal ‖conj (ψ x) * γ x y * ψ y‖ ≤ f x y + f y x
  unfold f
  rw [norm_mul, norm_mul, Complex.norm_conj, hs y x, ← add_mul]
  refine le_trans ?_ (mul_le_mul_right (hγ x y) _)
  unfold w
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_nonneg (sq_nonneg (‖ψ x‖ - ‖ψ y‖)) (norm_nonneg (γ x y))]

theorem norm_double {E : Type*} [MeasurableSpace E] {μ : Measure E} (f : E → E → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∫⁻ x, ∫⁻ y, ENNReal.ofReal ‖f x y‖ ∂μ ∂μ ≤ ENNReal.ofReal B) :
    ‖∫ x, ∫ y, f x y ∂μ ∂μ‖ ≤ B := by
  refine (ENNReal.ofReal_le_ofReal_iff hB).mp ?_
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm _)).trans
    (ENNReal.ofReal_toReal_le.trans ?_)
  refine le_trans (lintegral_mono fun x => ?_) h
  exact (ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm (f x))).trans
    ENNReal.ofReal_toReal_le

end BoseGas2D.Gas

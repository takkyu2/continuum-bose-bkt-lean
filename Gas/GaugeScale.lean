module

public import Gas.GaugeNormal
public import BoseGas2D.Gas.TiltPrice
import BoseGas2D.Gas.TiltPriceSum
import BoseGas2D.Gas.TiltLimitSum
import BoseGas2D.Gas.TiltLimitTaylor
import BoseGas2D.Gas.TiltPriceMix
import BoseGas2D.Gas.FieldBoundPotential

/-! # Interpolating with the zero field at the square of the requested amplitude -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Gauge

open TiltPrice FieldBound

variable {v : ℝ → ℝ≥0∞} {L T u θ a : ℝ} {f : Plane → ℝ} {k m n : ℕ}

theorem gradient_field (hL : 0 < L) (n : ℕ) (hf : ContDiff ℝ 3 f)
    (hp : ∀ x u, f (x + period L u) = f x) :
    IsPotential L (fun X : Fin n → Plane => ∑ i, ‖fderiv ℝ f (X i)‖^2) := by
  obtain ⟨M,hM⟩ := TiltLimit.exists_isSmooth hL hf hp
  have hz := isPotential_const L n 0
  simpa only [TiltLimit.tiltV, zero_sub, neg_neg] using
    isPotential_sub hz (TiltLimit.isPotential_tiltV hM hp hz)

theorem scale_field (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    (hf : ContDiff ℝ 3 f) (hp : ∀ x u, f (x + period L u) = f x)
    (B : Finset (Fin 2 → ZMod k)) (hu : 0 ≤ u) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hc : fieldTrace v L T m n (fun X => (∑ i, ‖fderiv ℝ f (X i)‖ ^ 2) +
      u * boxCount L k B X) ≤ Real.exp a * fieldTrace v L T m n 0) :
    fieldTrace v L T m n (fun X => ∑ i, ‖fderiv ℝ (θ • f) (X i)‖ ^ 2) ≤
      Real.exp (θ^2 * a) * fieldTrace v L T m n 0 := by
  let W (X : Fin n → Plane) := ∑ i, ‖fderiv ℝ f (X i)‖ ^ 2
  have hW : IsPotential L W := gradient_field hL n hf hp
  have hr : fieldTrace v L T m n W ≤ Real.exp a * fieldTrace v L T m n 0 :=
    (fieldTrace_mono hv hL hT m hW
      (isPotential_add hW (isPotential_const_mul (isPotential_boxCount hL k B n) u))
      fun X => le_add_of_nonneg_right (by positivity)).trans hc
  have h := fieldTrace_mix hv hL hT m n (α := Unit)
    (W := fun _ => W) (E := fun _ => a) (θ := fun _ => θ^2)
    (fun _ => hW) (fun _ => sq_nonneg _) (by simpa using pow_le_one₀ hθ hθ1 (n := 2))
    (fun _ => hr)
  have he (y : Plane) :
      ‖fderiv ℝ (θ • f) y‖^2 = θ^2 * ‖fderiv ℝ f y‖^2 := by
    rw [fderiv_const_smul (hf.differentiable (by norm_num) y),norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs]
  simp_rw [he,← Finset.mul_sum]
  simpa [W] using h

end BoseGas2D.Gas.Gauge

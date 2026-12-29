-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.Model
import Bulk.UnfoldHeat
import Bulk.GalerkinWave

/-!
# The Gaussian law with density `heat s`

The density `heat s` has total mass one, the laws form a semigroup under convolution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

open BoseGas2D.Gas

namespace Bulk.Sausage

/-- The law with density `heat s` in the covering space. -/
def heatLaw (s : ℝ) : Measure Space := volume.withDensity fun z => ENNReal.ofReal (heat s z)

theorem heat_pos {s : ℝ} (hs : 0 < s) (z : Space) : 0 < heat s z := by
  unfold heat; positivity

theorem continuous_heat (s : ℝ) : Continuous (heat s) := by
  unfold heat; fun_prop

theorem measurable_ofReal_heat (s : ℝ) : Measurable fun z => ENNReal.ofReal (heat s z) :=
  (continuous_heat s).measurable.ennreal_ofReal

theorem integral_heat {s : ℝ} (hs : 0 < s) : ∫ z, heat s z = 1 := by
  exact Unfold.integral_heat hs

theorem integrable_heat {s : ℝ} (hs : 0 < s) : Integrable (heat s) := by
  by_contra h
  have := integral_heat hs
  rw [integral_undef h] at this
  exact zero_ne_one this

theorem isProbabilityMeasure_heatLaw {s : ℝ} (hs : 0 < s) : IsProbabilityMeasure (heatLaw s) := by
  refine ⟨?_⟩
  rw [heatLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_heat hs)
      (Filter.Eventually.of_forall fun z => (heat_pos hs z).le), integral_heat hs,
    ENNReal.ofReal_one]

theorem charFun_heatLaw {s : ℝ} (hs : 0 < s) (t : Space) :
    charFun (heatLaw s) t = Complex.exp (-(s * ‖t‖ ^ 2 : ℝ)) := by
  rw [charFun_apply,heatLaw, integral_withDensity_eq_integral_toReal_smul
    (measurable_ofReal_heat s) (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have e := Galerkin.integral_heat_mul_cexp hs 0 t
  simp only [sub_zero,inner_zero_right,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] at e
  rw [← e]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (heat_pos hs z).le,Complex.real_smul,real_inner_comm z t,mul_comm _ Complex.I]

/-- The semigroup property of the heat kernel. -/
theorem heatLaw_conv_heatLaw {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    (heatLaw s).conv (heatLaw u) = heatLaw (s + u) := by
  have := isProbabilityMeasure_heatLaw hs
  have := isProbabilityMeasure_heatLaw hu
  have := isProbabilityMeasure_heatLaw (add_pos hs hu)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_conv, charFun_heatLaw hs, charFun_heatLaw hu, charFun_heatLaw (add_pos hs hu),
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

end Bulk.Sausage

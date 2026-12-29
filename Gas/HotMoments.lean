module

public import Gas.DiskAreaCost
public import BoseGas2D.Gas.HighTemperature
import BoseGas2D.Gas.InsertionCutoff
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Uniform control of every spatial moment in the normal regime -/

public section
noncomputable section
open MeasureTheory Set Module
open scoped ENNReal

namespace BoseGas2D.Gas.Disk
open LoopBounds

variable {ρ L T C c R : ℝ} {n : ℕ}

lemma exponential_int (hc : 0 < c) (k : ℕ) :
    Integrable (fun y : Plane => ‖y‖^k * Real.exp (-c * ‖y‖)) := by
  rw [integrable_fun_norm_addHaar volume (f := fun r : ℝ => r^k * Real.exp (-c*r))]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := ((finrank ℝ Plane - 1 + k : ℕ) : ℝ)) (by exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (by positivity)) one_pos hc
  simpa only [Real.rpow_one,Real.rpow_natCast,pow_add,smul_eq_mul,mul_assoc] using h

theorem moment_dominated (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (hC : 0 < C) (hc : 0 < c)
    (h : ∀ y, row ρ L T n 0 y ≤ C * Real.exp (-c * torusNorm L y)) (k : ℕ) :
    spatialMoment ρ L T n k ≤ C * ∫ y : Plane, ‖y‖^k * Real.exp (-c * ‖y‖) := by
  let f (y : Plane) := ‖y‖^k * Real.exp (-c * ‖y‖)
  have hmf : Measurable f := by unfold f; fun_prop
  have hf (y : Plane) : 0 ≤ f y := by unfold f; positivity
  have hm := integrable_radial hL (int_row hρ hL hT n 0) k
  change (∫ y in cell L, torusNorm L y ^ k * row ρ L T n 0 y) ≤ C * ∫ y, f y
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (integral_nonneg hf))).mp
  rw [ofReal_integral_eq_lintegral_ofReal hm (.of_forall fun y => mul_nonneg
       (pow_nonneg (Unfold.torusNorm_nonneg L y) k) (row_nonneg hρ hL hT n 0 y)),
       ENNReal.ofReal_mul hC.le, ofReal_integral_eq_lintegral_ofReal (exponential_int hc k)
       (.of_forall hf)]
  have hu : (∫⁻ y in cell L, ∑' u : Fin 2 → ℤ, ENNReal.ofReal (f (y + period L u))) =
      ∫⁻ y, ENNReal.ofReal (f y) := by
    simpa only [mul_one] using lintegral_cell_unfold hL hmf.ennreal_ofReal
      (F := fun _ => 1) measurable_const (fun _ _ => rfl)
  rw [← hu, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  obtain ⟨u,hu⟩ := Insertion.exists_torusNorm_eq hL y
  refine le_trans ?_ (mul_le_mul_right (ENNReal.le_tsum
    (f := fun u => ENNReal.ofReal (f (y + period L u))) u) _)
  rw [← ENNReal.ofReal_mul hC.le]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold f
  rw [← hu, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h y) (pow_nonneg (Unfold.torusNorm_nonneg L y) k)

theorem normal_moments (hρ : 1 ≤ ρ) (hT : 0 < T) (hR : 0 < R) (hq : insertionCost ρ T R < 1)
    (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ L → ((n+1 : ℕ) : ℝ) ≤ R*ρ*L^2 →
      spatialMoment ρ L T n k ≤ D := by
  obtain ⟨C,c,hC,hc,h⟩ := high_finite (one_pos.trans_le hρ) hT hR hq
  refine ⟨max 1 (C * ∫ y : Plane, ‖y‖^k * Real.exp (-c * ‖y‖)),lt_max_of_lt_left one_pos,
    fun n L hL hn => ?_⟩
  refine le_max_of_le_right (moment_dominated hρ (one_pos.trans_le hL) hT hC hc (fun y => ?_) k)
  simpa only [row,zero_add] using ((h n L hL hn).2.2.2 0 y).2.2

end BoseGas2D.Gas.Disk

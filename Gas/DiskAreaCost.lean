module

public import Gas.Spatial
import BoseGas2D.Gas.ConstantOrbital
import BoseGas2D.Gas.InsertionCutoff

/-! # Concentration estimate on a square torus, at arbitrary radius -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoseGas2D.Gas.Disk
open LoopBounds

variable {L R D : ℝ} {f : Plane → ℝ}

def areaCost : ℝ := 4 * Real.pi * Real.exp (1/4)

theorem areaCost_pos : 0 < areaCost := by unfold areaCost; positivity

theorem cell_distance (hL : 0 < L) {y : Plane} (hy : y ∈ cell L) : torusNorm L y ≤ 2*L := by
  have hl : BddBelow (range fun u : Fin 2 → ℤ => ‖y + period L u‖) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
  refine (ciInf_le hl 0).trans ?_
  rw [Unfold.period_zero, add_zero]
  nlinarith [norm_sq_le_of_mem_cell hy, norm_nonneg y]

theorem integrable_radial (hL : 0 < L) (hf : IntegrableOn f (cell L)) (k : ℕ) :
    IntegrableOn (fun y => torusNorm L y ^ k * f y) (cell L) := by
  refine (hf.norm.const_mul ((2*L)^k)).mono'
    (((Unfold.measurable_torusNorm L).pow_const k).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_cell L)] with y hy
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (Unfold.torusNorm_nonneg L y) k)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Unfold.torusNorm_nonneg L y)
    (cell_distance hL hy) k) (norm_nonneg (f y))

theorem near_origin (hL : 0 < L) (hR : 0 < R) (z : Plane) (hz : torusNorm L z ≤ R) :
    1 ≤ ENNReal.ofReal (areaCost * R^2) * pheat L (R^2) z := by
  obtain ⟨u,hu⟩ := Insertion.exists_torusNorm_eq hL z
  have ht : ENNReal.ofReal (heat (R^2) (z + period L u)) ≤ pheat L (R^2) z :=
    ENNReal.le_tsum (f := fun u => ENNReal.ofReal (heat (R^2) (z + period L u))) u
  have ha := areaCost_pos
  refine le_trans ?_ (mul_le_mul_right ht _)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold areaCost heat
  rw [show 4 * Real.pi * Real.exp (1 / 4) * R ^ 2 * ((4 * Real.pi * R ^ 2)⁻¹ *
      Real.exp (-‖z + period L u‖ ^ 2 / (4 * R ^ 2))) =
      Real.exp (1 / 4) * Real.exp (-‖z + period L u‖ ^ 2 / (4 * R ^ 2)) by
        field_simp, ← Real.exp_add, Real.one_le_exp_iff, ← hu]
  have he : torusNorm L z ^ 2 / (4 * R ^ 2) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Unfold.torusNorm_nonneg L z]
  rw [neg_div]
  linarith

theorem localize (hL : 0 < L) (hR : 0 < R) (hD : 0 ≤ D) (hf : IntegrableOn f (cell L))
    (hf0 : ∀ y, 0 ≤ f y) (hD' : ∀ y, f y ≤ D) :
    (∫ y in cell L, f y) ≤ D * (areaCost * R^2) +
      (∫ y in cell L, torusNorm L y ^ 2 * f y) / R^2 := by
  have ha := areaCost_pos
  have hb (y : Plane) := div_nonneg (mul_nonneg (sq_nonneg (torusNorm L y)) (hf0 y)) (sq_nonneg R)
  have hz : 0 ≤ (∫ y in cell L, torusNorm L y ^ 2 * f y) / R^2 := by
    rw [← integral_div]; exact integral_nonneg hb
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg (by positivity) hz)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hf (.of_forall hf0), ENNReal.ofReal_add (by positivity) hz,
    ← integral_div, ofReal_integral_eq_lintegral_ofReal
      ((integrable_radial hL hf 2).div_const _) (.of_forall hb)]
  have he : (∫⁻ y in cell L, pheat L (R^2) y) = 1 := by
    simpa using ConstantOrbital.lintegral_pheat hL (sq_pos_of_pos hR) 0
  have hm : Measurable fun y => ENNReal.ofReal (D * (areaCost * R^2)) * pheat L (R^2) y :=
    measurable_const.mul (measurable_pheat _ _)
  rw [← mul_one (ENNReal.ofReal (D * _)), ← he, ← lintegral_const_mul'
    _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hm]
  refine lintegral_mono fun y => ?_
  rcases le_total (torusNorm L y) R with h|h
  · refine le_add_right ?_
    rw [ENNReal.ofReal_mul hD, mul_assoc]
    exact (ENNReal.ofReal_le_ofReal (hD' y)).trans (by simpa using (mul_le_mul_right (near_origin hL hR y h) (ENNReal.ofReal D)))
  · refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
    rw [le_div_iff₀ (sq_pos_of_pos hR), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le h 2) (hf0 y)

end BoseGas2D.Gas.Disk

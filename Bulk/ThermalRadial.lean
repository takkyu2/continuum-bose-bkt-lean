module

public import Bulk.ThermalMass
public import Bulk.Spatial
public import Bulk.DiskArea
public import Bulk.Theta
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Every radial moment in thermal units -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Normal

open MeasureTheory Filter Topology
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {b L T C c : ℝ} {n : ℕ} {f : Space → ℝ}

open Kernel Bulk.LoopBounds Module Set

theorem cell_distance (hL : 0 < L) {y : Space} (hy : y ∈ cell L) : torusNorm L y ≤ 2*L := by
  have hl : BddBelow (range fun u : Fin 3 → ℤ => ‖y + period L u‖) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
  refine (ciInf_le hl 0).trans ?_
  rw [Unfold.period_zero, add_zero]
  nlinarith [norm_sq_le_of_mem_cell hy, norm_nonneg y]

theorem integrable_radial (hL : 0 < L) (hf : IntegrableOn f (cell L)) (k : ℕ) :
    IntegrableOn (fun y => torusNorm L y ^ k * f y) (cell L) := by
  refine (hf.norm.const_mul ((2*L)^k)).mono'
    (((measurable_torusNorm L).pow_const k).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    ?_
  filter_upwards [ae_restrict_mem (μ := volume) (Unfold.measurableSet_cell L)] with y hy
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (Unfold.torusNorm_nonneg L y) k)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Unfold.torusNorm_nonneg L y)
    (cell_distance hL hy) k) (norm_nonneg (f y))

lemma exponential_int (hc : 0 < c) (k : ℕ) :
    Integrable (fun y : Space => ‖y‖^k * Real.exp (-c * ‖y‖)) := by
  rw [integrable_fun_norm_addHaar volume (f := fun r : ℝ => r^k * Real.exp (-c*r))]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := ((finrank ℝ Space - 1 + k : ℕ) : ℝ)) (by exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (by positivity)) one_pos hc
  simpa only [Real.rpow_one,Real.rpow_natCast,pow_add,smul_eq_mul,mul_assoc] using h

theorem moment_dominated (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hC : 0 < C) (hc : 0 < c)
    (h : ∀ y, row v L T n 0 y ≤ C * Real.exp (-c * torusNorm L y)) (k : ℕ) :
    spatialMoment v L T n k ≤ C * ∫ y : Space, ‖y‖^k * Real.exp (-c * ‖y‖) := by
  let f (y : Space) := ‖y‖^k * Real.exp (-c * ‖y‖)
  have hmf : Measurable f := by unfold f; fun_prop
  have hf (y : Space) : 0 ≤ f y := by unfold f; positivity
  have hm := integrable_radial hL (int_row hv hL hT n 0) k
  change (∫ y in cell L, torusNorm L y ^ k * row v L T n 0 y) ≤ C * ∫ y, f y
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (integral_nonneg hf))).mp
  rw [ofReal_integral_eq_lintegral_ofReal hm (.of_forall fun y => mul_nonneg
       (pow_nonneg (Unfold.torusNorm_nonneg L y) k) (row_nonneg hv hL hT n 0 y)),
       ENNReal.ofReal_mul hC.le, ofReal_integral_eq_lintegral_ofReal (exponential_int hc k)
       (.of_forall hf)]
  have hu : (∫⁻ y in cell L, ∑' u : Fin 3 → ℤ, ENNReal.ofReal (f (y + period L u))) =
      ∫⁻ y, ENNReal.ofReal (f y) := by
    simpa only [mul_one] using lintegral_cell_unfold hL hmf.ennreal_ofReal
      (F := fun _ => 1) measurable_const (fun _ _ => rfl)
  rw [← hu, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  obtain ⟨u,hu⟩ := Soft.exists_torusNorm_eq hL y
  refine le_trans ?_ (mul_le_mul_right (ENNReal.le_tsum
    (f := fun u => ENNReal.ofReal (f (y + period L u))) u) _)
  rw [← ENNReal.ofReal_mul hC.le]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold f
  rw [← hu, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h y) (pow_nonneg (Unfold.torusNorm_nonneg L y) k)

def radial (c : ℝ) (k : ℕ) := ∫ y : Space, ‖y‖^k * Real.exp (-c * ‖y‖)

theorem radial_scale (hb : 0 < b) (c : ℝ) (k : ℕ) :
    radial (c*b) k = radial c k / b^3 / b^k := by
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun y : Space => ‖y‖^k * Real.exp (-c*‖y‖)) b (hR:=hb.le)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hb,mul_pow,mul_assoc,
    show finrank ℝ Space = 3 by simp [Space],smul_eq_mul,integral_const_mul] at h
  rw [eq_div_iff (by positivity : 0 < b^k).ne',mul_comm,div_eq_inv_mul]
  unfold radial
  simpa only [neg_mul,mul_assoc] using h

theorem moments (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hC : 0 < C) (hc : 0 < c)
    (h : ∀ x z, (densityMatrix v L T n x (x+z)).re ≤
      C * size n L * Real.exp (-c * Real.sqrt T * torusNorm L z)) (k : ℕ) :
    spatialMoment v L T n k * (Real.sqrt T)^k ≤
      C * radial c k * (size n L / thermal T) := by
  have hs := size_pos n hL
  have hb : 0 < Real.sqrt T := by positivity
  have hm : spatialMoment v L T n k ≤ C * size n L * radial (c * Real.sqrt T) k := by
    refine moment_dominated hv hL hT (mul_pos hC hs) (mul_pos hc hb) (fun y => ?_) k
    simpa only [row,zero_add,neg_mul] using h 0 y
  rw [radial_scale hb] at hm
  rw [thermal_eq hT]
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ Real.sqrt T ^ k)).trans_eq ?_
  field_simp

end Bulk.Normal

module

public import Bulk.ThermalEstimate
public import Bulk.DilateDensity

/-! # The invariant gas parameter and change to thermal units -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Normal

open MeasureTheory Filter Topology
open BoseGas2D.Gas BoseGas2D.Gas.Disk
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {b L : ℝ}

def scaled (v : Space → ℝ≥0∞) (b : ℝ) (y : Space) : ℝ≥0∞ :=
  ENNReal.ofReal ((b^2)⁻¹) * v (b⁻¹ • y)

lemma scaled_law (hb : 0 < b) (v : Space → ℝ≥0∞) :
    Dilate.related b v (scaled v b) := by
  intro x
  rw [scaled,inv_smul_smul₀ hb.ne']

lemma scaled_legal (hv : IsRepulsive v) (hb : 0 < b) : IsRepulsive (scaled v b) := by
  obtain ⟨A,ha,hA⟩ := hv.bounded
  obtain ⟨R,hr,hR⟩ := hv.finite_range
  refine ⟨(hv.measurable.comp (measurable_const_smul _)).const_mul _,
    fun x => by rw [scaled,scaled,smul_neg,hv.even],
    ⟨(b^2)⁻¹ * A,by positivity,fun x => ?_⟩,⟨b*R,by positivity,fun z hz => ?_⟩⟩
  · rw [scaled,ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (hA _) _
  · have h : R < ‖b⁻¹ • z‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
      exact (lt_inv_mul_iff₀ hb).mpr hz
    rw [scaled,hR _ h,mul_zero]

lemma mass_eq (hv : IsRepulsive v) : (∫ x, (v x).toReal) = strength v := by
  obtain ⟨A,_,hA⟩ := hv.bounded
  exact integral_toReal hv.measurable.aemeasurable
    (.of_forall fun x => lt_of_le_of_lt (hA x) ENNReal.ofReal_lt_top)

lemma mass (hv : IsRepulsive v) (hb : 0 < b) : strength (scaled v b) = b * strength v := by
  rw [← mass_eq (scaled_legal hv hb),← mass_eq hv]
  simp only [scaled,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ (b^2)⁻¹)]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
    (fun x => (v x).toReal) b⁻¹ (hR:=by positivity),
    show Module.finrank ℝ Space = 3 by simp [Space],smul_eq_mul]
  field_simp

lemma distance (hb : 0 < b) (L : ℝ) (z : Space) :
    torusNorm (b*L) (b • z) = b * torusNorm L z := by
  rw [torusNorm,torusNorm, Real.mul_iInf_of_nonneg hb.le]
  refine iInf_congr fun u => ?_
  rw [Dilate.shift,← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos hb]

lemma scaled_size (hb : 0 < b) (hL : 0 < L) (n : ℕ) :
    size n (b*L) = size n L / b^3 := by
  unfold size
  field_simp

lemma gas (hv : IsRepulsive v) (hb : 0 < b) (hL : 0 < L) (n : ℕ) :
    size n (b*L) * strength (scaled v b)^3 = size n L * strength v ^ 3 := by
  rw [mass hv hb,scaled_size hb hL]
  field_simp

lemma thermal_eq {T : ℝ} (hT : 0 < T) : thermal T = (Real.sqrt T)^3 := by
  rw [pow_succ,Real.sq_sqrt hT.le,← thermal_time hT]
  field_simp

end Bulk.Normal

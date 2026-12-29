module

public import Bulk.CoveLoss
public import Bulk.DilateHeat
public import Bulk.ThermalMass

/-! # A fixed potential gives a loss of order the square root of the temperature -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

lemma heat_units (hT : 0 < T) (hs : 0 < s) (p : Space) :
    Bulk.heat (s*(1/T)) p = thermal T * Bulk.heat s (Real.sqrt T • p) := by
  have hb := Real.sqrt_pos.mpr hT
  have h := Dilate.heat_scaled hb (show 0 ≤ s*(1/T) by positivity) p
  rw [show √T ^ 2 * (s * (1 / T)) = s by rw [Real.sq_sqrt hT.le];field_simp] at h
  rw [h,Normal.thermal_eq hT,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

lemma impact_low (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ a : ℝ, 0 < a ∧ ∀ T : ℝ, 0 < T → T ≤ 1 →
    ENNReal.ofReal (a*√T) ≤ ENNReal.ofReal (1/T) * impact v (1/T) := by
  obtain ⟨R,hR,hr⟩ := hv.finite_range
  let c := vacuum 1 * Real.exp (-(R^2)/4)
  have hc : 0 < c := mul_pos (vacuum_pos (by decide)) (Real.exp_pos _)
  refine ⟨c*strength v,mul_pos hc hi,fun T hT hu => ?_⟩
  have hl (x : Space) : ENNReal.ofReal (thermal T*c)*v x ≤ walk (1/T) 0 x * v x := by
    by_cases hx : ‖x‖ ≤ R
    · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      rw [sub_zero,← one_mul (1/T),heat_units hT one_pos]
      have hn : ‖√T • x‖ ≤ R := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr hT)]
        exact (mul_le_of_le_one_left (norm_nonneg x) (Real.sqrt_le_one.mpr hu)).trans hx
      apply mul_le_mul_of_nonneg_left _ (thermal_pos hT).le
      simp only [c,vacuum,Nat.cast_one,Bulk.heat,mul_one]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [norm_nonneg (√T • x)])) (by positivity)
    rw [hr x (lt_of_not_ge hx),mul_zero,mul_zero]
  rw [show c*strength v*√T = 1/T * (thermal T*c*strength v) by
    rw [← thermal_time hT]; ring,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (mul_pos (thermal_pos hT) hc).le,strength,ENNReal.ofReal_toReal (finite_strength hv),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (lintegral_mono hl) _

end Bulk.Cove

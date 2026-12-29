module

public import Bulk.DenseReturn
public import Bulk.ThickRatio

/-! # Uniform exponent for the renewal factor -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

variable {z : ℝ} {k : ℕ}

lemma exponent (hT : 0 < T) (hρ : 0 < ρ) (hs : strength v ≤ 16/ρ)
    (hc : (k:ℝ) * selfCost v k * thermal (max T 1) ≤ 1) :
    (k:ℝ)^2 * (selfCost v k * (1/T * thermal (max T 1))) +
      k * (8*ρ/thermal T * thermal T) * (1/T * strength v) ≤ 129*k/T := by
  have hp := thermal_pos hT
  rw [le_div_iff₀ hT]
  calc
    _ = k * (k * selfCost v k * thermal (max T 1)) + 8*k*(strength v * ρ) := by field_simp
    _ ≤ k * 1 + 8*k*16 := by
      have := (le_div_iff₀ hρ).mp hs
      gcongr
    _ = _ := by ring

lemma compensate (hT : 0 < T) (hρ : 0 < ρ) (hk : 1 ≤ k) (hs : strength v ≤ 16/ρ)
    (hc : (k:ℝ) * selfCost v k * thermal (max T 1) ≤ 1) :
    1 ≤ Soft.cycleCost ρ T k * weightCap v (8*ρ/thermal T) T (thermal (max T 1)) k := by
  have hp := thermal_pos hT
  have hz := vacuum_pos hk
  have he := Real.exp_le_exp.mpr (neg_le_neg (exponent hT hρ hs hc))
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  unfold weightCap Soft.cycleCost
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity))
  apply le_of_eq
  have h1 : (4 * Real.pi * (k * (1/T))) ^ (3/2:ℝ) =
      (vacuum k * thermal T)⁻¹ := by
    rw [← bare hT, Real.rpow_neg (by positivity),inv_inv]
  rw [h1,Real.exp_neg]
  field_simp

end Bulk.Dense

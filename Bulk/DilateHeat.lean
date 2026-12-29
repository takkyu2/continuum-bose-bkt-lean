module

public import Bulk.Model

/-! # Dilation of a free heat kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dilate

open MeasureTheory Module Set
open scoped ENNReal Pointwise

variable {b L t T ρ : ℝ} {n : ℕ} {v w : Space → ℝ≥0∞}

theorem heat_scaled (hb : 0 < b) (ht₀ : 0 ≤ t) (z : Space) :
    heat (b^2 * t) (b • z) = (b^3)⁻¹ * heat t z := by
  have ht : (b^2) ^ (-(3/2:ℝ)) = (b^3)⁻¹ := by
    rw [Real.rpow_neg (by positivity),← Real.rpow_natCast_mul hb.le]
    norm_num
  rw [heat,heat,norm_smul,Real.norm_eq_abs,abs_of_pos hb,
    show 4 * Real.pi * (b^2 * t) = b^2 * (4 * Real.pi * t) by ring,
    show -(b * ‖z‖)^2 / (4 * (b^2 * t)) = -‖z‖^2/(4*t) by
      rw [mul_pow,show 4 * (b^2 * t) = b^2 * (4*t) by ring,← mul_neg,
        mul_div_mul_left _ _ (by positivity)]]
  rw [Real.mul_rpow (by positivity) (by positivity),ht,mul_assoc]

theorem free_scaled (hb : 0 < b) (ht₀ : 0 ≤ t) (X Y : Fin n → Space) :
    freeKernel (b^2 * t) (b • X) (b • Y) =
      (b^(3*n))⁻¹ * freeKernel t X Y := by
  simp only [freeKernel,Pi.smul_apply,← smul_sub,heat_scaled hb ht₀,Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ,Fintype.card_fin,inv_pow,←pow_mul]

end Bulk.Dilate

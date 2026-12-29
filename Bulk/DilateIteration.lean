module

public import Bulk.DilateSpace
public import Bulk.DilateHeat

/-! # The time and space Jacobians in each Dyson term -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dilate

open MeasureTheory Module Set
open scoped ENNReal Pointwise

variable {b L t T ρ : ℝ} {n : ℕ} {v w : Space → ℝ≥0∞}

variable {U V : (Fin n → Space) → ℝ}

lemma scaled_step (hb : 0 < b) (hU : ∀ X, V (b • X) = (b^2)⁻¹ * U X) (k : ℕ)
    (ih : ∀ t, 0 ≤ t → ∀ X Y, dyson V k (b^2*t) (b • X) (b • Y) =
      (b^(3*n))⁻¹ * dyson U k t X Y) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (X Y : Fin n → Space) :
    (∫ Q, freeKernel (b^2*s) (b • X) Q * V Q * dyson V k (b^2*t - b^2*s) Q (b • Y)) =
      ((b^2)⁻¹ * (b^(3*n))⁻¹) *
        ∫ Q, freeKernel s X Q * U Q * dyson U k (t-s) Q Y := by
  rw [integral_on_space hb (fun Q =>
    freeKernel (b^2*s) (b • X) Q * V Q * dyson V k (b^2*t - b^2*s) Q (b • Y)),
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun Q => ?_)
  dsimp only
  rw [free_scaled hb hs,hU,← mul_sub,ih _ (sub_nonneg.mpr hst)]
  field_simp

theorem series (hb : 0 < b) (hU : ∀ X, V (b • X) = (b^2)⁻¹ * U X) (k : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (X Y : Fin n → Space) :
    dyson V k (b^2*t) (b • X) (b • Y) = (b^(3*n))⁻¹ * dyson U k t X Y := by
  induction k generalizing t X Y with
  | zero => exact free_scaled hb ht X Y
  | succ k ih =>
    rw [dyson,dyson]
    let F := fun u => ∫ Q, freeKernel u (b • X) Q * V Q * dyson V k (b^2*t - u) Q (b • Y)
    have h : (∫ s in (0:ℝ)..t, F (b^2 * s)) =
        ((b^2)⁻¹ * (b^(3*n))⁻¹) *
          ∫ s in (0:ℝ)..t, ∫ Q, freeKernel s X Q * U Q * dyson U k (t-s) Q Y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht] at hs
      exact scaled_step hb hU k ih hs.1 hs.2 X Y
    have H := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=t) F (b^2)
    rw [h,mul_zero,smul_eq_mul] at H
    rw [← H]
    field_simp

end Bulk.Dilate

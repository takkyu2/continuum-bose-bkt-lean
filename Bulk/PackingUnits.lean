module

public import Bulk.PackingShield

/-! # The dilute scaling in the integrated positive expansion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

open Activity
variable {κ q A C M δ H Q d ξ Y R ε τ : ℝ}

def coefficient (B : ℝ) := boost B * K * 16

lemma coefficient_pos (B : ℝ) : 0 < coefficient B :=
  mul_pos (mul_pos (boost_pos _) K_pos) (by norm_num)

lemma scales (hρ : 0 < ρ) (hd : 0 < d) (hr : 0 < r) (hr1 : r ≤ 1)
    (hM : 1 ≤ ξ*ρ) (hc : strength v ≤ 16/ρ) (B : ℝ) :
    Scales v B ((d/ρ)^2) r (coefficient B / ρ) (ξ*ρ) := by
  refine ⟨by positivity,hr,hr1,?_,hM⟩
  unfold loadFactor coefficient
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hc (mul_pos (boost_pos B) K_pos).le

lemma toll_scale (B : ℝ) (hd : 0 < d) (hρ : 0 < ρ)
    (hζ : 0 < ζ) (he : ρ*ζ^3=κ) (hξ : ξ ≤ 1) :
    ξ*ρ * (2*toll B ((d/ρ)^2) ζ) ≤ ζ * (2*boost B*factor*d^2/κ) := by
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hρ.le hξ)
    (mul_nonneg (by norm_num) (toll_pos B (by positivity) hζ).le)) (le_of_eq ?_)
  rw [← he]
  unfold toll
  field_simp

lemma price_scale (B : ℝ) (hd : 0 < d) (hρ : 0 < ρ)
    (hζ : 0 < ζ) (he : ρ*ζ^3=κ) (H r Q ξ δ : ℝ) :
    price B (H*ρ^2) ζ ((d/ρ)^2) r (Q/ρ) (ξ*ρ) δ =
      (H*d^2)*(ξ*ρ * (2*toll B ((d/ρ)^2) ζ)) +
        16*r^2*Q/κ + 32*Q/d + δ*ξ*Q/r^3 := by
  unfold price
  rw [Real.sqrt_sq (by positivity),← he]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp
  <;>ring

end Bulk.Packing

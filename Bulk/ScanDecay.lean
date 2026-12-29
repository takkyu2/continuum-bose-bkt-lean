module

public import Bulk.ScanPrice
public import Bulk.UnfoldHeat

/-! # The price of displacing an observed point by one unit -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}

variable {M : ℕ} {P u σ σ' δ : ℝ} {x x' a z b : Space}

def bufferCost (u P : ℝ) :=
  let N := fun t : ℝ => (4 * Real.pi * t) ^ (-(3/2:ℝ))
  (N (1/u) * N (1/u)) / (N 6 * N 96) * Real.exp (1 + u*P)

lemma buffer_pos (hu : 0 < u) (P : ℝ) : 0 < bufferCost u P := by
  unfold bufferCost;dsimp;positivity

lemma absorb (ha : ‖z-a‖ ≤ s) (hs : s^2 ≤ P) (hb : ‖b-a‖ ≤ 1)
    (hM : (M:ℝ)^2 ≤ 2 * ‖a-x‖^2 + 2 * ‖x'-z‖^2 + 8)
    {D : ℝ} (hu : 0 < u) (hD : 1/u ≤ D) (ht : 0 < σ) (ht' : σ ≤ 1)
    (ht₁ : 0 < σ') (ht₂ : σ' ≤ 1) (hd : 3*σ ≤ 2*D) (hd' : 3*σ' ≤ 2*D) :
    -‖a-x‖^2/(4*σ) + -‖x'-z‖^2/(4*σ') ≤
    1 + u*P + -2*((1:ℝ)/512*M^2) + -‖x'-x‖^2/(4*(2*D)) + -‖b-x‖^2/(4*96) := by
  have hD' : 0 < D := lt_of_lt_of_le (by positivity) hD
  have h₀ := retain (sq_nonneg ‖a-x‖) ht ht' hd
  have h₁ := retain (sq_nonneg ‖x'-z‖) ht₁ ht₂ hd'
  have h₂ := div_le_div_of_nonneg_right (drift (x:=x) (x':=x') ha hs)
    (by positivity : 0 ≤ 8*D)
  have h₃ : 5*P/(8*D) ≤ u*P := by
    rw [div_le_iff₀ (by positivity)]
    have hp := le_trans (sq_nonneg s) hs
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hu).mp hD) hp]
  have h₄ : ‖b-x‖^2 ≤ 2+2*‖a-x‖^2 := by
    have e := dist_triangle b a x
    simp only [dist_eq_norm] at e
    nlinarith [norm_nonneg (b-x),sq_nonneg (‖a-x‖-1)]
  rw [show 4*(2*D) = 8*D by ring]
  simp only [neg_div,add_div] at h₂ ⊢
  linarith [sq_nonneg ‖a-x‖,sq_nonneg ‖x'-z‖]

lemma prefactor {t t' : ℝ} (ht : 0 < t) (ht' : t ≤ t') :
    (4 * Real.pi * t') ^ (-(3/2:ℝ)) ≤ (4 * Real.pi * t) ^ (-(3/2:ℝ)) :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)

lemma kernels (ha : ‖z-a‖ ≤ s) (hs : s^2 ≤ P) (hb : ‖b-a‖ ≤ 1)
    (hM : (M:ℝ)^2 ≤ 2 * ‖a-x‖^2 + 2 * ‖x'-z‖^2 + 8)
    {D : ℝ} (hu : 0 < u) (hD : 1/u ≤ D) (hD' : D ≤ 3)
    (ht : 1/u ≤ σ) (ht' : σ ≤ 1) (ht₁ : 1/u ≤ σ') (ht₂ : σ' ≤ 1)
    (hd : 3*σ ≤ 2*D) (hd' : 3*σ' ≤ 2*D) :
    heat σ (a-x) * heat σ' (x'-z) ≤
      bufferCost u P * Real.exp (-2*((1:ℝ)/512*M^2)) * heat (2*D) (x'-x) * heat 96 (b-x) := by
  have hp := one_div_pos.mpr hu
  have hp' := hp.trans_le hD
  have h₁ := Real.exp_le_exp.mpr (absorb ha hs hb hM hu hD (hp.trans_le ht) ht'
    (hp.trans_le ht₁) ht₂ hd hd')
  simp only [Real.exp_add] at h₁
  have h₂ := mul_le_mul (prefactor hp ht) (prefactor hp ht₁)
    (by have := hp.trans_le ht₁; positivity) (by positivity)
  have h₃ := prefactor (by positivity : 0 < 2*D) (by linarith : 2*D ≤ 6)
  unfold heat bufferCost
  dsimp
  rw [mul_mul_mul_comm]
  refine (mul_le_mul h₂ h₁ (by positivity) (by positivity)).trans ?_
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ ((4 * Real.pi * (1/u)) ^ (-(3/2:ℝ)) *
      (4 * Real.pi * (1/u)) ^ (-(3/2:ℝ))) /
      ((4 * Real.pi * 6) ^ (-(3/2:ℝ)) * (4 * Real.pi * 96) ^ (-(3/2:ℝ))) *
      Real.exp (1+u*P) * Real.exp (-2*((1:ℝ)/512*M^2)) *
      Real.exp (-‖x'-x‖^2/(4*(2*D))) * (4 * Real.pi * 96) ^ (-(3/2:ℝ)) *
      Real.exp (-‖b-x‖^2/(4*96)))
  convert h₄ using 1
  · field_simp
    rw [Real.exp_add]
  · ring

end Bulk.Scan

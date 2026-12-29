module

public import Bulk.NetPins

/-! # Geometric bounds for the accumulated cost -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {b m j k K J d : ℕ} {a p q : ℝ}


lemma dyadic_big (hj : 15 ≤ j) : (32768:ℝ) ≤ 2^j :=
  le_trans (by norm_num : (32768:ℝ) ≤ 2^15) (pow_le_pow_right₀ (by norm_num) hj)

lemma tol_initial (hJ : 15 ≤ J) (hj : j ≤ J) (hp : p + 2*q ≤ 1/8) :
    p + 2*q + sliceError j (smallTol J) ≤ 1/4 := by
  have h : (2:ℝ)^j ≤ 2^J := pow_le_pow_right₀ (by norm_num) hj
  have h1 := dyadic_big hJ
  have h2 : 4 * (64 * (2:ℝ)^j) * ((2:ℝ)^(2*J))⁻¹ ≤ 1/8 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),two_mul J,pow_add]
    nlinarith
  unfold sliceError boost smallTol
  linarith

lemma fine_small (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hd : 2*j ≤ 2^d) :
    fine q d ≤ 2 / ((2:ℝ)^j)^2 := by
  unfold fine
  have h1 := pow_le_pow_left₀ hq hq' (2^d : ℕ)
  have h2 := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) hd
  refine (mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_comm 2 j,pow_mul,one_div,inv_pow,inv_pow,div_eq_mul_inv]

lemma price_scalar {u v : ℝ} (hu : 32768 ≤ u) (hv : v ≤ 32 * u^7) :
    (1+v) * ((64*u)*(u^20)⁻¹ + 4*(64*u)*(u^20)⁻¹) ≤ 1/u^2 := by
  have h0 : 1 ≤ u := by linarith
  have hp : 0 < u := by linarith
  have h1 : 1+v ≤ 33*u^7 := by linarith [one_le_pow₀ h0 (n := 7)]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (64*u)*(u^20)⁻¹ +
    4*(64*u)*(u^20)⁻¹)).trans ?_
  have h2 : 10560 ≤ u^10 := by
    linarith [pow_le_pow_right₀ h0 (show 1 ≤ 10 by decide)]
  field_simp
  linarith only [h2]

lemma allowance_increment (hj : 15 ≤ j) (hk : k < j) :
    allowance k + 5 / ((2:ℝ)^j)^2 ≤ allowance j := by
  have h : (2:ℝ)^(k+1) ≤ 2^j := pow_le_pow_right₀ (by norm_num) hk
  rw [pow_succ] at h
  have hh : (2:ℝ) / 2^j ≤ ((2:ℝ)^k)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hu := dyadic_big hj
  have ht : (5:ℝ) / ((2:ℝ)^j)^2 ≤ (1 / 2^j) / 32 := by
    field_simp;linarith
  unfold allowance
  rw [show (2:ℝ)/2^j=2*(2^j:ℝ)⁻¹ by ring] at hh
  rw [one_div] at ht
  linarith only [ht,hh]

end Bulk.Net

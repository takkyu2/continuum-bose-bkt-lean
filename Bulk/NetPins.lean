module

public import Bulk.NetExtend

/-! # Accounting for the pins and the comparison scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {b m j k K J d : ℕ} {a p q : ℝ}


def pinsAt (K j : ℕ) := K * 2^(64*j)
def requests (j : ℕ) : ℕ := 2^(20*j)
def smallTol (J : ℕ) := ((2:ℝ)^(2*J))⁻¹
def tol (j : ℕ) := ((2:ℝ)^(20*j))⁻¹
def allowance (j : ℕ) : ℝ := (1 - ((2:ℝ)^j)⁻¹)/32

lemma allowance_nn (j : ℕ) : 0 ≤ allowance j := by
  have h := inv_le_one_of_one_le₀ (one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2))
  exact div_nonneg (sub_nonneg.mpr h) (by norm_num)

lemma allowance_le (j : ℕ) : allowance j ≤ 1/32 :=
  div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by norm_num)

lemma requests_tol (j : ℕ) : (requests j:ℝ) * tol j = 1 := by
  unfold requests tol
  push_cast
  exact mul_inv_cancel₀ (by positivity)

lemma pins_min (K j : ℕ) : K * 2^j ≤ pinsAt K j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

lemma pins_step (K : ℕ) (hj : 3 ≤ j) (hk : 2*k ≤ j) :
    K * 2^j + (requests j + 1) * pinsAt K k ≤ pinsAt K j := by
  have hx : requests j + 1 ≤ 2^(20*j+1) := by
    rw [pow_succ];unfold requests
    have : 0 < (2:ℕ)^(20*j) := by positivity
    omega
  have h1 : (requests j + 1) * pinsAt K k ≤ K * 2^(20*j+1+64*k) := by
    rw [pow_add,mul_left_comm]
    exact Nat.mul_le_mul_right _ hx
  have h2 : (2:ℕ)^j + 2^(20*j+1+64*k) ≤ 2^(64*j) := by
    have h3 : (2:ℕ)^j ≤ 2^(20*j+1+64*k) := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : (2:ℕ)^(20*j+1+64*k+1) ≤ 2^(64*j) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at h4
    omega
  exact (Nat.add_le_add_left h1 _).trans (by rw [← mul_add];exact Nat.mul_le_mul_left _ h2)

lemma scale_initial (hj : j ≤ J) (hc : 256 * fee b a * K ≤ 2^J) :
    Scale b (2^(6*J)) a (K * 2^j) 0 (smallTol J) := by
  unfold Scale smallTol
  push_cast
  rw [pow_zero,mul_one,← mul_assoc]
  have ht := mul_le_mul hc (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj)
    (by positivity) (by positivity)
  refine ht.trans (le_of_eq ?_)
  rw [inv_pow,← div_eq_mul_inv,eq_div_iff (by positivity),← pow_mul,← pow_add,← pow_add]
  congr 1;omega

lemma scale_step (hk : j ≤ 3*k) (hc : 256 * fee b a * K ≤ m)
    (ha : (2:ℝ)^330 ≤ a) :
    Scale b m a (pinsAt K j) k (tol j) := by
  unfold Scale pinsAt tol
  push_cast
  rw [← mul_assoc,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc,
    ← pow_mul,← pow_add]
  refine mul_le_mul hc ?_ (by positivity) (by positivity)
  exact le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 64*j+20*j*2 ≤ 330*k by omega))
    (by rw [pow_mul];exact pow_le_pow_left₀ (by positivity) ha _)

end Bulk.Net

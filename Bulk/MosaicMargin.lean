module

public import Bulk.NetParameters

/-! # Error bounded independently of the depth of the cube -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net
open Block Wire Classical

namespace Panel
variable {b j k K J d : ℕ} {a p q : ℝ}

def margin (p q : ℝ) (J j : ℕ) :=
  p + 2*q + (256 + 5*(1-((2:ℝ)^j)⁻¹)) / 2^J

lemma margin_basic (p q : ℝ) (J j : ℕ) :
    p + 2*q + 256/2^J ≤ margin p q J j := by
  have h0 := inv_le_one_of_one_le₀ (one_le_pow₀ (n:=j) (by norm_num : (1:ℝ) ≤ 2))
  unfold margin
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) (by positivity))

lemma margin_nn (h : Plan b J a p q K) (j : ℕ) : 0 ≤ margin p q J j := by
  have := h.budget.ppos
  have := h.budget.qpos
  exact le_trans (by positivity) (margin_basic p q J j)

lemma margin_max (p q : ℝ) (J j : ℕ) :
    margin p q J j ≤ p + 2*q + 261/2^J := by
  unfold margin
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (by linarith [show 0 ≤ ((2:ℝ)^j)⁻¹ by positivity]) (by positivity))

lemma initial_fit (p q : ℝ) (hj : j ≤ J) :
    p + 2*q + sliceError j (smallTol J) ≤ margin p q J j := by
  have hh : (2:ℝ)^j ≤ 2^J := pow_le_pow_right₀ (by norm_num) hj
  apply le_trans _ (margin_basic p q J j)
  apply add_le_add le_rfl
  unfold sliceError boost smallTol
  rw [two_mul J,pow_add]
  field_simp
  linarith

lemma margin_step (p q : ℝ) (hj : J ≤ j) (hk : k < j) :
    margin p q J k + 5 / ((2:ℝ)^j)^2 ≤ margin p q J j := by
  have h1 : (2:ℝ)^J ≤ 2^j := pow_le_pow_right₀ (by norm_num) hj
  have h2 : (2:ℝ)^(k+1) ≤ 2^j := pow_le_pow_right₀ (by norm_num) hk
  rw [pow_succ] at h2
  have h3 : (2:ℝ)/2^j ≤ ((2:ℝ)^k)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h4 : 5 / ((2:ℝ)^j)^2 ≤ 5 * ((2:ℝ)^j)⁻¹ / 2^J := by
    field_simp;linarith
  apply le_trans (add_le_add le_rfl h4)
  unfold margin
  rw [add_assoc,← add_div]
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_eq_mul_inv] at h3
  linarith only [h3]

lemma margin_cost (h : Plan b J a p q K) (hj : J < j) (hk : k < j)
    (hd : d ≤ k) (hv : vol b d ≤ (2:ℝ)^j) (he : 2*j ≤ 2^d) :
    margin p q J k + charge b (2^(6*J)) j d k (tol j) (tol j) q ≤ margin p q J j := by
  have h1 := h.start.trans hj.le
  have h2 := price_scalar (dyadic_big h1) (small_capacity hj.le hv)
  have h3 := fine_small h.budget.qpos.le h.budget.half he
  have h4 := fine_small h.budget.qpos.le h.budget.half
    (he.trans (Nat.pow_le_pow_right (by decide) hd))
  unfold charge sliceError boost tol
  rw [mul_comm 20 j,pow_mul (2:ℝ) j 20]
  refine le_trans (add_le_add le_rfl (add_le_add (add_le_add h2 h3) h4)) ?_
  refine le_trans (le_of_eq ?_) (margin_step p q hj.le hk)
  ring

end Panel
end Bulk.Net

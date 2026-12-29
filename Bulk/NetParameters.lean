module

public import Bulk.NetPlan

/-! # Fixing all parameters before the number of vertices is chosen -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {b m j k K J d : ℕ} {a p q : ℝ}


lemma defect_price (b : ℕ) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ q ≤ 1/2 ∧ (b:ℝ)^6 * (8*p)^8 ≤ q ∧
      7*q ≤ p^4 ∧ p + 2*q ≤ 1/8 := by
  let r := (b:ℝ)^6 * (8:ℝ)^9 + 32
  have h1 : 32 ≤ r := le_add_of_nonneg_left (by positivity)
  have h0 : 0 < r := by linarith
  let p := r⁻¹
  have hp : 0 < p := by unfold p;positivity
  have h2 : r*p = 1 := mul_inv_cancel₀ h0.ne'
  have h3 : p ≤ 1/32 := by nlinarith
  have h4 : p^4 ≤ p := pow_le_of_le_one hp.le (by linarith) (by decide)
  have h5 := (mul_le_mul_of_nonneg_left h4 h0.le).trans h2.le
  refine ⟨p,p^4/8,hp,by positivity,by linarith,?_,by linarith [pow_pos hp 4],by linarith⟩
  have h6 := mul_le_mul_of_nonneg_right h5 (pow_nonneg hp.le 4)
  unfold r at h6
  linarith only [h6,pow_pos hp 8]

lemma big_start (b K : ℕ) (u : ℝ) :
    ∃ J : ℕ, 15 ≤ J ∧ 12*b*(3*b) ≤ J ∧ K ≤ 2^J ∧ u ≤ 2^J := by
  obtain ⟨n,hn⟩ := exists_nat_gt u
  let J := 15 + 12*b*(3*b) + K + n
  have h : J < 2^J := Nat.lt_two_pow_self
  refine ⟨J,by unfold J;omega,by unfold J;omega,by unfold J at *;omega,hn.le.trans ?_⟩
  exact_mod_cast (show n ≤ 2^J by unfold J at *;omega)

lemma choose_plan (h : Wide b a) (ha : (2:ℝ)^330 ≤ a) :
    ∃ J p q K, Plan b J a p q K := by
  obtain ⟨p,q,hp,hq,h1,h2,h3,h4⟩ := defect_price b
  obtain ⟨K,hK⟩ := exists_nat_gt (72/q^2)
  obtain ⟨J,hJ,hl,hk,hc⟩ := big_start b K
    (max (256 * fee b a * K) (4608 * fee b a / q^2))
  have h5 := Nat.pow_le_pow_right (show 0 < 2 by decide) (show J ≤ 6*J by omega)
  obtain ⟨h6,h7⟩ := max_le_iff.mp hc
  refine ⟨J,p,q,K,⟨?_,hJ,hl,ha,h4,h6⟩⟩
  refine ⟨h,?_,hp,hq,h1,h2,h3,?_,(div_le_iff₀ (by positivity)).mp hK.le,by omega⟩
  · exact le_trans (le_self_pow₀ (by norm_num) (by decide)) ha
  · exact (div_le_iff₀ (by positivity)).mp (h7.trans (by exact_mod_cast h5))

theorem parameters : ∃ b J a p q K, Plan b J a p q K := by
  let a := (2:ℝ)^330
  obtain ⟨b,hb⟩ := exists_nat_gt (960*a)
  obtain ⟨J,p,q,K,h⟩ := choose_plan (b := b) (a := a)
    ⟨one_le_pow₀ (by norm_num),hb.le⟩ le_rfl
  exact ⟨b,J,a,p,q,K,h⟩

end Bulk.Net

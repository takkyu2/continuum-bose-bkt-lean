module

public import Bulk.PillarPeak

/-! # A fixed large base and the separation needed to compare all its boxes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net

open Block Wire Classical Filter

variable {b m j k K J t : ℕ} {a p q w : ℝ}

structure Engine (b J : ℕ) (a p q : ℝ) (K : ℕ) : Prop where
  plan : Plan b J a p q K
  price : 9*q ≤ p^4
  tiny : q ≤ 1/65536
  gain : (b:ℝ)^7 * (2:ℝ)^512 * 2 ≤ a^8

lemma strong_defect (b : ℕ) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ q ≤ 1/65536 ∧ (b:ℝ)^6 * (8*p)^8 ≤ q ∧
      9*q ≤ p^4 ∧ p + 2*q ≤ 1/8 := by
  let r := (b:ℝ)^6 * 16 * (8:ℝ)^8 + 65536
  have h1 : 65536 ≤ r := le_add_of_nonneg_left (by positivity)
  have h0 : 0 < r := by linarith
  let p := r⁻¹
  have hp : 0 < p := by unfold p;positivity
  have h2 : r*p = 1 := mul_inv_cancel₀ h0.ne'
  have h3 : p ≤ 1/65536 := by nlinarith
  have h4 : p^4 ≤ p := pow_le_of_le_one hp.le (by linarith) (by decide)
  have h5 := (mul_le_mul_of_nonneg_left h4 h0.le).trans h2.le
  refine ⟨p,p^4/16,hp,by positivity,by linarith,?_,by linarith [pow_pos hp 4],by linarith⟩
  have h6 := mul_le_mul_of_nonneg_right h5 (pow_nonneg hp.le 4)
  unfold r at h6
  linarith only [h6,pow_pos hp 8]

lemma choose_engine (h : Wide b a) (ha : (2:ℝ)^330 ≤ a)
    (hg : (b:ℝ)^7 * (2:ℝ)^512 * 2 ≤ a^8) :
    ∃ J p q K, Engine b J a p q K := by
  obtain ⟨p,q,hp,hq,h1,h2,h3,h4⟩ := strong_defect b
  obtain ⟨K,hK⟩ := exists_nat_gt (72/q^2)
  obtain ⟨J,hJ,hl,hk,hc⟩ := big_start b K
    (max (256 * fee b a * K) (4608 * fee b a / q^2))
  have h5 := Nat.pow_le_pow_right (show 0 < 2 by decide) (show J ≤ 6*J by omega)
  obtain ⟨h6,h7⟩ := max_le_iff.mp hc
  refine ⟨J,p,q,K,⟨?_,hJ,hl,ha,h4,h6⟩,h3,h1,hg⟩
  refine ⟨h,?_,hp,hq,by linarith,h2,by linarith,?_,(div_le_iff₀ (by positivity)).mp hK.le,by omega⟩
  · exact le_trans (le_self_pow₀ (by norm_num) (by decide)) ha
  · exact (div_le_iff₀ (by positivity)).mp (h7.trans (by exact_mod_cast h5))


theorem engine : ∃ b J a p q K, Engine b J a p q K := by
  let a := (2:ℝ)^1014
  let b := (2:ℕ)^1024
  have hs : 960 * a ≤ b := by
    unfold a b
    rw [Nat.cast_pow,Nat.cast_ofNat]
    rw [show 1024 = 10+1014 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by norm_num : (960:ℝ) ≤ 2^10) (by positivity)
  have hg : (b:ℝ)^7 * (2:ℝ)^512 * 2 ≤ a^8 := by
    unfold a b
    rw [Nat.cast_pow,Nat.cast_ofNat]
    rw [← pow_mul,← pow_add,← pow_succ,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  obtain ⟨J,p,q,K,h⟩ := choose_engine (b := b) (a := a)
    ⟨one_le_pow₀ (by norm_num),hs⟩ (pow_le_pow_right₀ (by norm_num) (by decide)) hg
  exact ⟨b,J,a,p,q,K,h⟩

end Bulk.Net

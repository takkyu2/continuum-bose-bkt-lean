module

public import Bulk.MosaicMargin

/-! # Choose the graph constants at any prescribed accuracy -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net
open Block Wire Classical

def Refined (b m : ℕ) (ε : ℝ) := ∃ J a p q K, Plan b J a p q K ∧ m = 2^(6*J) ∧
  p + 2*q + 261/2^J ≤ ε

namespace Panel
variable {b m j k K J d : ℕ} {a p q : ℝ}

lemma defect_price (b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ q ≤ 1/2 ∧ (b:ℝ)^6 * (8*p)^8 ≤ q ∧
      7*q ≤ p^4 ∧ p + 2*q ≤ 1/8 ∧ p + 2*q ≤ ε/2 := by
  let r := (b:ℝ)^6 * (8:ℝ)^9 + 32 + 6/ε
  have h1 : 32 ≤ r := by unfold r; linarith [show (0:ℝ) ≤ (b:ℝ)^6 * 8^9 by positivity,show 0 ≤ 6/ε by positivity]
  have h0 : 0 < r := by linarith
  let p := r⁻¹
  have hp : 0 < p := by unfold p;positivity
  have h2 : r*p = 1 := mul_inv_cancel₀ h0.ne'
  have h3 : p ≤ 1/32 := by nlinarith
  have h4 : p^4 ≤ p := pow_le_of_le_one hp.le (by linarith) (by decide)
  have h5 := (mul_le_mul_of_nonneg_left h4 h0.le).trans h2.le
  have he' : 6/ε ≤ r := le_add_of_nonneg_left (by positivity)
  have hx : p ≤ ε/6 := by
    have hh := (mul_le_mul_of_nonneg_right he' hp.le).trans h2.le
    rw [div_mul_eq_mul_div,div_le_iff₀ he] at hh
    linarith
  refine ⟨p,p^4/8,hp,by positivity,by linarith,?_,by linarith [pow_pos hp 4],by linarith,by linarith⟩
  have h6 := mul_le_mul_of_nonneg_right h5 (pow_nonneg hp.le 4)
  unfold r at h6
  have hz : 0 ≤ 6/ε * p^8 := by positivity
  linarith only [h6,pow_pos hp 8,hz]

lemma tune {ε : ℝ} (he : 0 < ε) (h : Wide b a) (ha : (2:ℝ)^330 ≤ a) :
    ∃ m, Refined b m ε := by
  obtain ⟨p,q,hp,hq,h1,h2,h3,h4,h5'⟩ := defect_price b he
  obtain ⟨K,hK⟩ := exists_nat_gt (72/q^2)
  obtain ⟨J,hJ,hl,hk,hc⟩ := big_start b K
    (max (max (256 * fee b a * K) (4608 * fee b a / q^2)) (522/ε))
  have h5 := Nat.pow_le_pow_right (show 0 < 2 by decide) (show J ≤ 6*J by omega)
  obtain ⟨hc',hm⟩ := max_le_iff.mp hc
  obtain ⟨h6,h7⟩ := max_le_iff.mp hc'
  have hs : 261/(2:ℝ)^J ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ he] at hm
    linarith
  refine ⟨_,J,a,p,q,K,⟨?_,hJ,hl,ha,h4,h6⟩,rfl,by linarith only [hs,h5']⟩
  refine ⟨h,?_,hp,hq,h1,h2,h3,?_,(div_le_iff₀ (by positivity)).mp hK.le,by omega⟩
  · exact le_trans (le_self_pow₀ (by norm_num) (by decide)) ha
  · exact (div_le_iff₀ (by positivity)).mp (h7.trans (by exact_mod_cast h5))


end Panel
end Bulk.Net

module

public import Gas.Translate
public import Gas.Rates

/-! # Polynomial accuracy at any prescribed degree -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sparse

open MeasureTheory Finset Planar Rates Filter
open scoped ENNReal
variable {n : ℕ} [NeZero n] {p : ℝ}

lemma levels (hp : 0 < p) (hp1 : p < 1) (e : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ k r : ℕ,
      (p^(4*e))^k ≤ step n^e ∧ (1/2:ℝ)^r ≤ step n^e * p^k ∧
      (k:ℝ) * (r*k) ≤ n*p^k := by
  have hs : 0 < p^2 := by positivity
  have hl : p^2 < 1 := pow_lt_one₀ hp.le hp1 two_ne_zero
  obtain ⟨H,hH⟩ := exists_pow_lt_of_lt_one
    (show 0 < p^(4*e+1) by positivity) (by norm_num : (1/2:ℝ) < 1)
  have hH1 : 0 < H := by
    by_contra! he
    have he' : H = 0 := by omega
    rw [he',pow_zero] at hH
    exact hH.not_ge (pow_le_one₀ hp.le hp1.le)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (exponential
    (neg_pos.mpr (Real.log_neg hp hp1)) (show 0 < (H:ℝ) by positivity) 3)
  filter_upwards [positive,below one_pos,below (pow_pos hs (K+1))] with n hn hn1 hnK
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near_of_lt_one hn hn1 hs hl
  have hkK : K+1 ≤ k := by
    by_contra! h
    exact hk.not_ge (hnK.trans (pow_le_pow_of_le_one hs.le hl.le h))
  have hk0 : 0 < k := by omega
  have hsmall : (p^(4*e))^k ≤ step n^e := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hk.le e)
    simp only [← pow_mul]
    apply pow_le_pow_of_le_one hp.le hp1.le
    calc 2*(k+1)*e ≤ 2*(2*k)*e := by gcongr <;> omega
      _ = 4*e*k := by ring
  refine ⟨k,H*k,hsmall,?_,?_⟩
  · rw [pow_mul]
    refine le_trans (pow_le_pow_left₀ (by positivity) hH.le k) ?_
    rw [pow_succ,mul_pow]
    exact mul_le_mul_of_nonneg_right hsmall (by positivity)
  have hu := hK k (by omega)
  rw [neg_mul,neg_neg,mul_comm (Real.log p),Real.exp_nat_mul,Real.exp_log hp,step,inv_pow] at hu
  have hnp : 0 < (n:ℝ) := by by_contra! h; unfold step at hn; exact hn.not_ge (inv_nonpos.mpr h)
  rw [step,inv_le_iff_one_le_mul₀ hnp,← pow_mul,show 2*k=k+k by omega,pow_add] at hk'
  apply (mul_le_mul_iff_left₀ (pow_pos hp k)).mp
  push_cast
  calc _ = (H*p^k)*(k:ℝ)^3 := by ring
    _ ≤ 1 := (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
    _ ≤ _ := by linarith only [hk']

end BoseGas2D.Gas.Sparse

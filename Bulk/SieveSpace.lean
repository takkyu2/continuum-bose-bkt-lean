module

public import Bulk.SieveZone

/-! # The overlap budget for certificates of size at most j / 32 -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sieve

open Block Route Wire Classical

variable {b j k : ℕ} {S T U : Finset Point} {p : ℝ}

def allowance (b j : ℕ) : ℝ := vol b j / (4*(b:ℝ)^3)
def cap (b j : ℕ) : ℝ := allowance b j / ((j:ℝ)+1)

lemma zone_budget (hb : 24 ≤ b) (hs : S.card ≤ j*j) (hk : 32 * 2^k ≤ j) :
    ((zone b j k S).card:ℝ) * ((b:ℝ)^6*2)^(2^k : ℕ) ≤ cap b j := by
  have hbr : (24:ℝ) ≤ b := by exact_mod_cast hb
  have hb' : (1:ℝ) ≤ b := by linarith
  have hn : (j:ℝ)+1 ≤ 2^j := by exact_mod_cast (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
  have hs' : (S.card:ℝ) ≤ (2^j)*(2^j) := by
    have hh : (j:ℝ) ≤ 2^j := by linarith
    exact le_trans (by exact_mod_cast hs : (S.card:ℝ) ≤ j*j) (mul_self_le_mul_self (by positivity) hh)
  unfold cap allowance
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2^j * 2^j * vol b k) * ((b:ℝ)^6*b)^(2^k : ℕ) * 2^j * (b*b^3) := by
      have hv : 0 ≤ vol b k := by unfold vol;positivity
      have hc := (zone_le b j k S).trans (mul_le_mul_of_nonneg_right hs' hv)
      gcongr <;> linarith
    _ = (8:ℝ)^j * (b:ℝ)^(3*k) * b^(7*2^k) * b^4 := by
      unfold vol
      rw [← pow_succ, pow_mul, pow_mul, show (8:ℝ) = 2*2*2 by norm_num,
        mul_pow (2*2),mul_pow 2 2]
      ring
    _ ≤ (b:ℝ)^j * (b:ℝ)^(3*k) * b^(7*2^k) * b^4 := by gcongr;linarith
    _ ≤ vol b j := by
      unfold vol
      rw [← pow_add,← pow_add,← pow_add,← pow_mul]
      have ha : k < 2^k := Nat.lt_two_pow_self
      exact pow_le_pow_right₀ hb' (by omega)

lemma cap_sum (b j : ℕ) : ∑ _ ∈ Finset.Icc 0 j, cap b j = allowance b j := by
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one,cap]
  field_simp

end Bulk.Sieve

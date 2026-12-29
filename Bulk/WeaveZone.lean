module

public import Bulk.SieveLong

/-! # A vanishing relative charge for repeated use of short certificates -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sieve.Sharp
open Block Route Wire Classical

variable {b j k : ℕ} {S T U : Finset Point} {p : ℝ}


lemma overlap (hb : 24 ≤ b) (hs : S.card ≤ j*j) (hk : 32 * 2^k ≤ j) :
    2^j * (((zone b j k S).card:ℝ) * ((b:ℝ)^6*2)^(2^k : ℕ)) ≤ cap b j := by
  have hbr : (24:ℝ) ≤ b := by exact_mod_cast hb
  have hb' : (1:ℝ) ≤ b := by linarith
  have hn : (j:ℝ)+1 ≤ 2^j := by exact_mod_cast (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
  have hs' : (S.card:ℝ) ≤ (2^j)*(2^j) := by
    have hh : (j:ℝ) ≤ 2^j := by linarith
    exact le_trans (by exact_mod_cast hs : (S.card:ℝ) ≤ j*j) (mul_self_le_mul_self (by positivity) hh)
  unfold cap allowance
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2^j * ((2^j * 2^j * vol b k) * ((b:ℝ)^6*b)^(2^k : ℕ)) * 2^j * (b*b^3) := by
      have hv : 0 ≤ vol b k := by unfold vol;positivity
      have hc := (zone_le b j k S).trans (mul_le_mul_of_nonneg_right hs' hv)
      gcongr <;> linarith
    _ = (16:ℝ)^j * (b:ℝ)^(3*k) * b^(7*2^k) * b^4 := by
      unfold vol
      rw [← pow_succ, pow_mul, pow_mul, show (16:ℝ) = 2*2*2*2 by norm_num,
        mul_pow (2*2*2),mul_pow (2*2),mul_pow 2 2]
      ring
    _ ≤ (b:ℝ)^j * (b:ℝ)^(3*k) * b^(7*2^k) * b^4 := by gcongr;linarith
    _ ≤ vol b j := by
      unfold vol
      rw [← pow_add,← pow_add,← pow_add,← pow_mul]
      have ha : k < 2^k := Nat.lt_two_pow_self
      exact pow_le_pow_right₀ hb' (by omega)

lemma extra_at (hb : 24 ≤ b) (hs : S.card ≤ j*j) (k : ℕ) :
    2^j * (∑ z ∈ region b j, ∑ T ∈ records b j k z, extra b j S T) ≤ cap b j := by
  have hb' : 1 ≤ b := le_trans (by decide) hb
  by_cases hk : 32 * 2^k ≤ j
  · have sub : zone b j k S ⊆ region b j := by
      intro z hz
      obtain ⟨x,_,hn⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_filter.mp hn).1
    rw [← Finset.sum_subset (f := fun z => ∑ T ∈ records b j k z, extra b j S T) sub (fun z hz h => Finset.sum_eq_zero fun T ht =>
      ite_eq_right (fun he => h (in_zone hz ht he.2)))]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (overlap hb hs hk)
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [mul_pow]
    have h : ((records b j k z).card:ℝ) ≤ ((b:ℝ)^6)^(2^k : ℕ) := by
      exact_mod_cast records_card hb' j k z
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^(2^k : ℕ)))
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun T ht => ?_
    unfold extra
    split
    · rw [(records_size ht).2]
    · positivity
  · have he (z : Point) (T : Finset Point) (ht : T ∈ records b j k z) :
        extra b j S T = 0 := by simp [extra,short,(records_size ht).2,hk]
    rw [Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero (he z),mul_zero]
    unfold cap allowance vol
    positivity

lemma extra_sum (hb : 24 ≤ b) (hs : S.card ≤ j*j) :
    2^j * tabulate b j (extra b j S) ≤ allowance b j := by
  unfold tabulate
  rw [Finset.sum_comm,Finset.mul_sum,← cap_sum b j]
  exact Finset.sum_le_sum fun k _ => extra_at hb hs k

end Bulk.Sieve.Sharp

module

public import Bulk.SieveLong
public import Bulk.BraidToll

/-! # The empty first generation in the count of marked certificates -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sieve.Sharp
open Block Route Wire Classical

variable {b j k : ℕ} {S T U : Finset Point} {p : ℝ}


lemma count (b j k : ℕ) (z : Point) :
    (records b j k z).card ≤ (b^6)^(2^k-1) := by
  rcases (records b j k z).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨S,hs⟩ := h
  obtain ⟨_,x,hx,_⟩ := Finset.mem_filter.mp hs
  refine le_trans (Finset.card_le_card ?_) (choices_card b k x)
  intro T ht
  obtain ⟨_,y,hy,h⟩ := Finset.mem_filter.mp ht
  rw [descend_unique hx hy]
  exact h.1

lemma fresh (hb : 24 ≤ b) (hp : Fine b p) (j : ℕ) :
    tabulate b j (fun T => (2*p)^T.card) ≤ 4*p*vol b j := by
  have h0 := hp.1
  have h1 : 1 ≤ b := by omega
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have ht (z : Point) (k : ℕ) : (b:ℝ)^6 * (∑ T ∈ records b j k z, (2*p)^T.card) ≤
      ((b:ℝ)^6*(2*p))^(2^k : ℕ) := by
    have he := Finset.sum_congr (rfl : records b j k z = _) fun T hT =>
      congrArg (fun i : ℕ => (2*p)^i) (records_size hT).2
    rw [he,Finset.sum_const,nsmul_eq_mul,← mul_assoc,mul_pow ((b:ℝ)^6)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hh : ((records b j k z).card:ℝ) ≤ ((b:ℝ)^6)^(2^k-1:ℕ) := by exact_mod_cast count b j k z
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
    rw [← pow_succ',Nat.sub_add_cancel (Nat.one_le_two_pow)]
  have hq : (b:ℝ)^6 * (2*p) ≤ 1/2 := by
    have h := hp.scale h1 0 (by decide)
    norm_num at h
    linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (b:ℝ)^6)
  unfold tabulate
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum (Finset.Icc 0 j)]
  refine (Finset.sum_le_sum (fun z (_ : z ∈ region b j) =>
    (Finset.sum_le_sum fun k _ => ht z k).trans
      (double_tail (by positivity) hq j 0))).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,region,cast_size]
  norm_num
  ring

end Bulk.Sieve.Sharp

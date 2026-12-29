module

public import Bulk.RouteToll

/-! # A uniform linear cost for all discarded sites -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route
open Block Wire Classical
open scoped ENNReal
variable {b j : ℕ} {p : ℝ}

lemma tabulate_fee {p : ℝ} (hb : 1 ≤ b) (hp : 0 ≤ p) (h : (b:ℝ)^6 * p ≤ 1/2) (j : ℕ) :
    tabulate b j (fun T => p^T.card) ≤ vol b j * (2 * ((b:ℝ)^6 * p)) := by
  have ht (z : Point) (k : ℕ) :
      ∑ T ∈ records b j k z, p^T.card ≤ ((b:ℝ)^6 * p)^(2^k : ℕ) := by
    have h1 := Finset.sum_congr (rfl : records b j k z = _) fun T hT =>
      congrArg (fun i : ℕ => p^i) (records_size hT).2
    rw [h1,Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right
      (show ((records b j k z).card:ℝ) ≤ ((b:ℝ)^6)^(2^k) by exact_mod_cast records_card hb j k z)
      (by positivity : 0 ≤ p^(2^k : ℕ))).trans ?_
    rw [← mul_pow]
  refine (Finset.sum_le_sum (fun z (_ : z ∈ region b j) =>
    (Finset.sum_le_sum fun k _ => ht z k).trans
      (double_tail (by positivity) h j 0))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,region,cast_size];simp

lemma site_fee (hb : 1 ≤ b) (hp : 0 ≤ p) (h : (b:ℝ)^6 * (2*p) ≤ 1/2) (j : ℕ) :
    ∑ U ∈ (region b j).powerset, price b j p U * p^U.card ≤
      vol b j * (2 * ((b:ℝ)^6 * (2*p))) := by
  rw [← addFlags_eq b j p (fun U => p^U.card)]
  exact (tabulate_mono fun _ hT => (addFlags_exp hT p).le).trans
    (tabulate_fee hb (by positivity) h j)

lemma toll_fee (hb : 1 ≤ b) (hp : 0 ≤ p) (h : (b:ℝ)^6 * (2*p) ≤ 1/2) (j : ℕ) :
    ∑ U ∈ (region b j).powerset, toll b 1 j p U * ENNReal.ofReal (p^U.card) ≤
      ENNReal.ofReal (16 * (b:ℝ)^6 * p * vol b j) := by
  have ht (U : Finset Point) : 0 ≤ 4 * price b j p U :=
    mul_nonneg (by positivity) (price_nn hp _ _ _)
  simp_rw [toll,Nat.cast_one,mul_one,← ENNReal.ofReal_mul (ht _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (ht _) (pow_nonneg hp _))]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [mul_assoc (4:ℝ),← Finset.mul_sum]
  linarith only [site_fee hb hp h j]

end Bulk.Route

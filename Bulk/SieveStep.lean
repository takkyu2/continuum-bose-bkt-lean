module

public import Bulk.SieveSpace

/-! # Charge disjoint certificates at their full cost and overlaps by volume -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sieve

open Block Route Wire Classical

variable {b j k : ℕ} {S T U : Finset Point} {p : ℝ}

def extra (_b j : ℕ) (S : Finset Point) (T : Finset Point) : ℝ :=
  if short j T ∧ ¬ Disjoint T S then (2:ℝ)^T.card else 0

lemma extra_nn (b j : ℕ) (S T : Finset Point) : 0 ≤ extra b j S T := by
  unfold extra;split <;> positivity

lemma extra_at (hb : 24 ≤ b) (hs : S.card ≤ j*j) (k : ℕ) :
    ∑ z ∈ region b j, ∑ T ∈ records b j k z, extra b j S T ≤ cap b j := by
  have hb' : 1 ≤ b := le_trans (by decide) hb
  by_cases hk : 32 * 2^k ≤ j
  · have sub : zone b j k S ⊆ region b j := by
      intro z hz
      obtain ⟨x,_,hn⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_filter.mp hn).1
    rw [← Finset.sum_subset (f := fun z => ∑ T ∈ records b j k z, extra b j S T) sub (fun z hz h => Finset.sum_eq_zero fun T ht =>
      ite_eq_right (fun he => h (in_zone hz ht he.2)))]
    refine le_trans ?_ (zone_budget hb hs hk)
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
    rw [Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero (he z)]
    unfold cap allowance vol
    positivity

lemma extra_sum (hb : 24 ≤ b) (hs : S.card ≤ j*j) :
    tabulate b j (extra b j S) ≤ allowance b j := by
  unfold tabulate
  rw [Finset.sum_comm,← cap_sum b j]
  exact Finset.sum_le_sum fun k _ => extra_at hb hs k

end Bulk.Sieve

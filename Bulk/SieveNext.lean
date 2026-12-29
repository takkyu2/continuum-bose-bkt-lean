module

public import Bulk.SieveStep

/-! # One step for a high moment of the short-certificate charge -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sieve

open Block Route Wire Classical

variable {b j k : ℕ} {S T U : Finset Point} {p : ℝ}

lemma fresh_sum (hb : 1 ≤ b) (hp : Fine b p) (j : ℕ) :
    tabulate b j (fun T => (2*p)^T.card) ≤ allowance b j := by
  have h0 := hp.1
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  let q := 2*p*(b:ℝ)^3
  have h1 := tabulate_small hb (by unfold q; positivity : 0 ≤ q) (hp.scale hb 3 (by decide)) j
  unfold allowance
  rw [div_mul_eq_div_div,le_div_iff₀ (by positivity)]
  refine le_trans ?_ h1
  simp only [tabulate,Finset.sum_mul]
  refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun k _ =>
    Finset.sum_le_sum fun T ht => ?_
  unfold q
  rw [mul_pow (2*p)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_self_pow₀ (one_le_pow₀ hb') (by rw [(records_size ht).2];positivity)

def budget (b j : ℕ) : ℝ := vol b j / (2*(b:ℝ)^3)

lemma small_step (hb : 24 ≤ b) (hp : Fine b p) (hs : S.card ≤ j*j) :
    ∑ U ∈ sets b j, small b j p U * p^(S ∪ U).card ≤ p^S.card * budget b j := by
  have h0 := hp.1
  have hb' : 1 ≤ b := le_trans (by decide) hb
  rw [small,coeff_apply b j p _ (fun U => p^(S ∪ U).card)]
  have hm (T : Finset Point) (ht : T ⊆ region b j) :
      (if short j T then addFlags (region b j) p (fun U => p^(S ∪ U).card) T else 0) ≤
        p^S.card * ((2*p)^T.card + extra b j S T) := by
    have hn := extra_nn b j S T
    split
    next h =>
      by_cases hd : Disjoint T S
      · rw [fresh_eq p ht hd]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn) (by positivity)
      · refine (repeat_le h0 hp.2.1 ht S).trans ?_
        rw [extra,ite_eq_left ⟨h,hd⟩]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    · positivity
  refine (tabulate_mono hm).trans ?_
  have h1 := add_le_add (fresh_sum hb' hp j) (extra_sum hb hs)
  rw [show allowance b j + allowance b j = budget b j by
    unfold allowance budget;ring] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (pow_nonneg h0 _))
  simp only [tabulate,Finset.mul_sum,mul_add,Finset.sum_add_distrib,le_refl]

end Bulk.Sieve

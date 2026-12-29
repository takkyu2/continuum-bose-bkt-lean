module

public import Bulk.WeaveZone
public import Bulk.WeaveFresh

/-! # High moments at a prescribed small density of bad sites -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sieve.Sharp
open Block Route Wire Classical

variable {b j k : ℕ} {S T U : Finset Point} {p : ℝ}
variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {F : Ω → Finset Point} {Z : ℝ}

def limit (b j : ℕ) (p : ℝ) := p * (b:ℝ)^3 * vol b j

lemma extra_le (hb : 24 ≤ b) (hs : S.card ≤ j*j) (hj : 1 ≤ p * (2:ℝ)^j) :
    tabulate b j (extra b j S) ≤ p*vol b j := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hv : 0 ≤ vol b j := by unfold vol;positivity
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^j by positivity)
  refine (extra_sum hb hs).trans ?_
  unfold allowance
  calc
    _ ≤ vol b j := div_le_self hv (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hb'))
    _ ≤ _ := by rw [← mul_assoc,mul_comm _ p];exact le_mul_of_one_le_left hv hj

lemma small_step (hb : 24 ≤ b) (hp : Fine b p) (hj : 1 ≤ p * (2:ℝ)^j) (hs : S.card ≤ j*j) :
    ∑ U ∈ sets b j, small b j p U * p^(S ∪ U).card ≤ p^S.card * limit b j p := by
  have h0 := hp.1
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
  have h1 := add_le_add (fresh hb hp j) (extra_le hb hs hj)
  have h2 : 4*p*vol b j + p*vol b j ≤ limit b j p := by
    have hh : (24:ℝ) ≤ b := by exact_mod_cast hb
    have h3 : 5 ≤ (b:ℝ)^3 := by linarith [le_self_pow₀ (show (1:ℝ) ≤ b by linarith) (by decide : (3:ℕ) ≠ 0)]
    have hv : 0 ≤ vol b j := by unfold vol; positivity
    unfold limit
    linarith only [mul_le_mul_of_nonneg_left h3 (mul_nonneg h0 hv)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg h0 _))
  simp only [tabulate,Finset.mul_sum,mul_add,Finset.sum_add_distrib,le_refl]

lemma moment (hb : 24 ≤ b) (hp : Fine b p) (hj : 1 ≤ p * (2:ℝ)^j) (hZ : 0 ≤ Z)
    (h : ∀ U ⊆ region b j, joint w F U ≤ Z * p^U.card)
    (r : ℕ) (hs : S ⊆ region b j) (hd : S.card + r*j ≤ j*j) :
    charge w F b j p S r ≤ Z * p^S.card * limit b j p ^ r := by
  induction r generalizing S with
  | zero => simpa only [charge,joint,pow_zero,mul_one] using h S hs
  | succ r ih =>
    have hB : 0 ≤ limit b j p := by unfold limit vol;have := hp.1;positivity
    have hh := Nat.succ_mul r j
    rw [hh] at hd
    rw [peel,pow_succ,show Z * p^S.card * (limit b j p ^ r * limit b j p) =
        Z * limit b j p ^ r * (p^S.card * limit b j p) by ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (small_step hb hp hj (by omega : S.card ≤ j*j))
      (by positivity : 0 ≤ Z * limit b j p ^ r))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun U hu => ?_
    by_cases hU : short j U
    · unfold short at hU
      have ha := Finset.card_union_le S U
      have hc := ih (Finset.union_subset hs (Finset.mem_powerset.mp hu)) (by omega)
      refine (mul_le_mul_of_nonneg_left hc (coeff_nn hp.1 (short j) U (b := b) (j := j))).trans_eq ?_
      unfold small
      ring
    · rw [coeff_vanish hU]
      simp

end Bulk.Sieve.Sharp

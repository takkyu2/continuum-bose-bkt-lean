module

public import Bulk.WeaveStep

/-! # Summing the small and large certificates under conditioning -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sieve.Sharp
open Block Route Wire Classical

variable {b j k : ℕ} {S T U : Finset Point} {p : ℝ}
variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {F : Ω → Finset Point} {Z : ℝ}

lemma balance (hb : 0 < b) (hp : 0 < p) (j : ℕ) :
    ((b:ℝ)^6*p*vol b j) / ((b:ℝ)^6*p*vol b j)^j * limit b j p ^ j = (b:ℝ)^6*p := by
  have hv : 0 < vol b j := by unfold vol;positivity
  have h : ((b:ℝ)^6*p*vol b j)^j = limit b j p ^ j * vol b j := by
    rw [show (b:ℝ)^6*p*vol b j = limit b j p * (b:ℝ)^3 by unfold limit;ring,mul_pow]
    rfl
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity),h]
  ring

lemma short_bound (hb : 24 ≤ b) (hp : Fine b p) (hp' : 0 < p) (hs : 1 ≤ p*2^j) (hj : j ≠ 0) (hZ : 0 ≤ Z)
    (hw : ∀ x, 0 ≤ w x) (h : ∀ U ⊆ region b j, joint w F U ≤ Z * p^U.card) :
    ∑ x, w x * pay b j (small b j p) (F x) ≤ (∑ x, w x) * ((b:ℝ)^6*p*vol b j) + Z*((b:ℝ)^6*p) := by
  have hb0 : 0 < b := by omega
  have hV : 0 < vol b j := by unfold vol;positivity
  let A := (b:ℝ)^6*p*vol b j
  let R := A / A^j
  have ha : 0 < A := by unfold A; positivity
  have hr : 0 ≤ R := by unfold R; positivity
  have hm := moment hb hp hs hZ h j (Finset.empty_subset _) (by simp)
  simp only [charge,Finset.empty_subset,mark_true,mul_one,Finset.card_empty,pow_zero] at hm
  replace hm := mul_le_mul_of_nonneg_left hm hr
  rw [mul_left_comm R Z,show R * limit b j p ^ j = (b:ℝ)^6*p from balance hb0 hp' j] at hm
  refine le_trans ?_ (add_le_add le_rfl hm)
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 := pay_nn (b := b) (j := j) (coeff_nn (b := b) (j := j) hp.1 (short j)) (F x)
  have h2 := mul_le_mul_of_nonneg_left (pointwise h1 ha hj) (hw x)
  rw [mul_add,mul_left_comm (w x) (A/A^j)] at h2
  exact h2

theorem cost (hb : 24 ≤ b) (hp : Fine b p) (hp' : 0 < p) (hs : 1 ≤ p*2^j) (hj : j ≠ 0) (hZ : 0 ≤ Z)
    (hw : ∀ x, 0 ≤ w x) (h : ∀ U ⊆ region b j, joint w F U ≤ Z * p^U.card) :
    ∑ U ∈ sets b j, price b j p U * joint w F U ≤ (∑ x, w x) * ((b:ℝ)^6*p*vol b j) + Z := by
  have hb' : 1 ≤ b := by omega
  have h1 : (b:ℝ)^6*p ≤ 1/2 := by
    have ht : (b:ℝ)^6 * (2*p) ≤ 1/8 := by simpa using hp.scale hb' 0 (by decide)
    linarith
  have hh := short_bound hb hp hp' hs hj hZ hw h
  rw [linear] at hh
  have hl := (charge_sum (a := big b j p) (coeff_nn hp.1 _) h).trans
    (mul_le_mul_of_nonneg_left (large_sum hb' hp j) hZ)
  simp_rw [price_split,add_mul,Finset.sum_add_distrib]
  exact (add_le_add hh hl).trans (by linarith only [hZ,mul_le_mul_of_nonneg_left h1 hZ])

end Bulk.Sieve.Sharp

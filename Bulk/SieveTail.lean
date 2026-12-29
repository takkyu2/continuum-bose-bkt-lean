module

public import Bulk.SieveMoment

/-! # A first-moment loss of at most half a unit under arbitrary conditioning -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sieve

open Block Route Wire Classical

variable {b j k : ℕ} {S T U : Finset Point} {p : ℝ}
variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {F : Ω → Finset Point} {Z : ℝ}

lemma pointwise {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hj : j ≠ 0) :
    x ≤ a + a / a^j * x^j := by
  rcases le_total x a with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have hx' := ha.trans_le h
  have ht := le_self_pow₀ ((one_le_div ha).mpr h) hj
  rw [div_pow,div_le_div_iff₀ ha (by positivity)] at ht
  refine le_trans ?_ (le_add_of_nonneg_left ha.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm a]
  exact ht

lemma identity (hb : 0 < b) (j : ℕ) :
    vol b j/2 / (vol b j/2)^j * budget b j ^ j = 1/2 := by
  have h : 0 < vol b j := by unfold vol;positivity
  rw [budget,div_mul_eq_div_div,div_pow (vol b j/2)]
  rw [show ((b:ℝ)^3)^j = vol b j from rfl]
  field_simp

lemma short_bound (hb : 24 ≤ b) (hp : Fine b p) (hj : j ≠ 0) (hZ : 0 ≤ Z)
    (hw : ∀ x, 0 ≤ w x) (h : ∀ U ⊆ region b j, joint w F U ≤ Z * p^U.card) :
    ∑ x, w x * pay b j (small b j p) (F x) ≤ (∑ x, w x) * (vol b j/2) + Z/2 := by
  have hb0 : 0 < b := by omega
  have hV : 0 < vol b j := by unfold vol;positivity
  let A := vol b j/2
  let R := A / A^j
  have ha : 0 < A := by unfold A; positivity
  have hr : 0 ≤ R := by unfold R; positivity
  have hm := moment hb hp hZ h j (Finset.empty_subset _) (by simp)
  simp only [charge,Finset.empty_subset,mark_true,mul_one,Finset.card_empty,pow_zero] at hm
  replace hm := mul_le_mul_of_nonneg_left hm hr
  rw [mul_left_comm R Z,show R * budget b j ^ j = 1/2 from identity hb0 j,
    show Z * (1/2) = Z/2 by ring] at hm
  refine le_trans ?_ (add_le_add le_rfl hm)
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 := pay_nn (b := b) (j := j) (coeff_nn (b := b) (j := j) hp.1 (short j)) (F x)
  have h2 := mul_le_mul_of_nonneg_left (pointwise h1 ha hj) (hw x)
  rw [mul_add,mul_left_comm (w x) (A/A^j)] at h2
  exact h2

end Bulk.Sieve

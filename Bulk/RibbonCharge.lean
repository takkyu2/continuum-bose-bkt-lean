module

public import Mathlib

/-! # Exponential payment for two orientations of a local exchange -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

/-- Fraction of a common upper integral lost after inserting local interactions.
The zero denominator never needs to be divided out of an inequality. -/
def loss (s d : ℝ) := max (1 - s/d) 0

variable {s d x y a b p q : ℝ}

lemma loss_unit (hs : 0 ≤ s) (hd : 0 ≤ d) : 0 ≤ loss s d ∧ loss s d ≤ 1 :=
  ⟨le_max_right _ _,max_le (sub_le_self _ (div_nonneg hs hd)) zero_le_one⟩

lemma loss_charge (hs : 0 ≤ s) (h : s ≤ d) :
    Real.exp (loss s d) * s ≤ d := by
  rcases eq_or_lt_of_le (hs.trans h) with he|hd
  · have : s = 0 := by linarith
    rw [this,mul_zero,he]
  rw [loss,max_eq_left (sub_nonneg.mpr ((div_le_one hd).mpr h))]
  have hx : s/d ≤ Real.exp (-(1-s/d)) := by
    linarith [Real.add_one_le_exp (-(1-s/d))]
  rw [Real.exp_neg] at hx
  have hy := (div_le_iff₀ hd).mp hx
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).mp hy

lemma loss_split (hd : 0 ≤ d) (h : x + y ≤ s + d) :
    loss s d ≤ loss x d + loss y d := by
  rcases hd.eq_or_lt with he|hd
  · subst d; norm_num [loss]
  have ha := div_le_div_of_nonneg_right h hd.le
  rw [add_div,add_div,div_self hd.ne'] at ha
  unfold loss
  exact max_le (by linarith [le_max_left (1-x/d) 0,le_max_left (1-y/d) 0])
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

lemma orientation (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : 2*a ≤ d) (h₂ : 2*b ≤ d)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    (p-q)*a + (q-p)*b ≤ 2 * loss (a+b) d * (a+b) := by
  have hv : (p-q)*a + (q-p)*b ≤ a+b := by
    nlinarith [hp.1,hp.2,hq.1,hq.2]
  have hw : (p-q)*a + (q-p)*b ≤ d-(a+b) := by
    rcases le_total p q with h|h
    · have hh : (p-q)*a + (q-p)*b ≤ b-a ∨ (p-q)*a + (q-p)*b ≤ 0 := by
        rcases le_total a b with ht|ht
        · left; nlinarith [hp.1,hq.2]
        right; nlinarith
      rcases hh with hh|hh <;> linarith
    have hh : (p-q)*a + (q-p)*b ≤ a-b ∨ (p-q)*a + (q-p)*b ≤ 0 := by
      rcases le_total b a with ht|ht
      · left; nlinarith [hq.1,hp.2]
      right; nlinarith
    rcases hh with hh|hh <;> linarith
  have hd : 0 ≤ d := by linarith
  rcases hd.eq_or_lt with he|hd
  · rw [show a = 0 by linarith, show b = 0 by linarith]; simp
  have he : d-(a+b) ≤ loss (a+b) d * d := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le)
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hd.ne']
  rcases le_total d (2*(a+b)) with h|h
  · exact hw.trans (he.trans (by
      nlinarith [mul_le_mul_of_nonneg_left h (loss_unit (add_nonneg ha hb) hd.le).1]))
  have hl : 1 ≤ 2*loss (a+b) d := by
    apply le_of_mul_le_mul_right _ hd
    linarith
  exact hv.trans (le_mul_of_one_le_left (add_nonneg ha hb) hl)

lemma exp_tangent (s t : ℝ) : s ≤ t + Real.exp (-t) * Real.exp s := by
  rw [← Real.exp_add]
  linarith [Real.add_one_le_exp (-t+s)]

end Bulk.Ribbon

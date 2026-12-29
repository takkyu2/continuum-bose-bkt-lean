module

public import Bulk.TidePrice

/-! # A common exponential rate for the three tails -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tide
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin Marsh Shoal Fen
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}
    {f : Space → ℝ} {π : Perm (Fin n)} {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

lemma merge (hy : 2 ≤ s) (h : 2*s ≤ a) (h' : 2*s ≤ b) (h'' : 2*s ≤ c) :
    fac (-a)+(fac (-b)+fac (-c)) ≤ fac (-s) := by
  have hz : 3 ≤ fac s := by
    have hh : (3:ℝ) ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    simpa [fac] using ENNReal.ofReal_le_ofReal hh
  refine le_trans (add_le_add (fac_le.mpr (neg_le_neg h))
    (add_le_add (fac_le.mpr (neg_le_neg h')) (fac_le.mpr (neg_le_neg h'')))) ?_
  rw [show ∀ x : ℝ≥0∞, x+(x+x) = 3*x by intro x;ring]
  exact le_trans (mul_le_mul_left hz _) (by rw [fac_mul,show s + -(2*s) = -s by ring])

def rate (I δ : ℝ) := min (δ/2) (I/8)

lemma rate_pos (hi : 0 < strength v) (hδ : 0 < δ) : 0 < rate (strength v) δ :=
  lt_min (by positivity) (by positivity)

lemma combine (hd : 0 < d) (hT : 0 < T) (hi : 0 < strength v) (hx : 0 ≤ x)
    (hy : 2 ≤ rate (strength v) δ*(d/T)*x) :
    fac (-(δ*(d*(1/T))*x)) + (fac (-(d*strength v/T/2*(x/2))) + fac (-(d*strength v/T/2*x))) ≤
      fac (-(rate (strength v) δ*(d/T)*x)) := by
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left (δ/2) (strength v/8))
    (show 0 ≤ d/T*x by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right (δ/2) (strength v/8))
    (show 0 ≤ d/T*x by positivity)
  have hp : 0 ≤ strength v*(d/T*x) := by positivity
  apply merge hy <;> unfold rate <;> simp only [div_eq_mul_inv] at * <;> linarith

lemma high (hd : 0 < d) (hT : 0 < T) (hi : 0 < strength v) (hd' : d ≤ 1)
    (hm : 0 < m) (hu : 0 < u) (hc : 0 < c) (ht : (√T)^3 ≤ θ*d)
    (hθ : θ ≤ 1) (he : θ ≤ (strength v*(c*u/2/strength v))^2) :
    2 ≤ c*(d/T)*target m u d := by
  have hp := allowance hT hd hi (show 0 < c*u/2/strength v by positivity)
    (le_refl (1:ℝ)) hd' ht hθ he
  rw [cubed hd,one_pow,show d*strength v/T*(c*u/2/strength v*(1/√d)) =
    (c*(d/T)*(u/√d))/2 by field_simp] at hp
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  refine le_trans (by linarith : 2 ≤ c*(d/T)*(u/√d)) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hu.le hm') (Real.sqrt_nonneg d)

end Bulk.Tide

module

public import Bulk.TwistFormula
public import Bulk.FluxUniform

/-! # Fourth moment bound for the total winding in any unit direction -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gust
open MeasureTheory Cut Bulk.Vector Half.Flux
open scoped ENNReal Nat

variable {n k : ℕ} {v : Space → ℝ≥0∞} {L T d t r A ε c η M δ : ℝ} {z : Space}

open Kernel Limit

lemma max_at_zero (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < t) (n : ℕ) (x : Space) :
    (translated v L t n x).toReal ≤ ∑' g : Move n, wt v L t g := by
  have e := (total_moment hv hl ht n 0 0).2
  norm_num [drift] at e
  rw [e]
  refine ENNReal.toReal_mono (trans_fin hv hl ht _ _) (lintegral_mono fun X => ?_)
  simp only [add_zero]
  have h := symHeat_am hv hl ht X (fun i => X i + x)
  rw [symHeat_add hv hl ht, ← two_mul] at h
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h

lemma gaussian (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < t) (n : ℕ) (z : Space) (r : ℝ) :
    (∑' g : Move n, wt v L t g * Real.exp (r * projected z g.shift)) ≤
      Real.exp (n*t*‖z‖^2/L^2 * r^2) * ∑' g : Move n, wt v L t g := by
  rw [(total_moment hv hl ht n z r).2]
  exact mul_le_mul_of_nonneg_left (max_at_zero hv hl ht n _) (Real.exp_pos _).le

lemma power_exp (x : ℝ) : (x^2/2)^2 ≤ 6 * (Real.exp x + Real.exp (-x)) := by
  have h : |x|^4/(24:ℝ) ≤ Real.exp |x| := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp _ (abs_nonneg x) 4
  rw [show |x|^4 = x^4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,pow_mul]] at h
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h
    linarith [Real.exp_pos (-x)]
  rw [abs_of_nonpos hx] at h
  linarith [Real.exp_pos x]

def component (z : Space) (w : Wind) := ∑ i, z i * (w i:ℝ)

lemma component_eq (z : Space) (u : Lifts n) :
    component z (∑ j, u j) = projected z u := by
  simp [component,projected,Finset.sum_apply]

def rate (L T : ℝ) (n : ℕ) := L^2 * T / (2*n)

def square (L T : ℝ) (n : ℕ) (z : Space) (w : Wind) :=
  rate L T n * (component z w)^2

lemma square_nn (ht : 0 < T) (n : ℕ) (z : Space) (w : Wind) : 0 ≤ square L T n z w := by
  unfold square rate
  positivity

def scale (L T : ℝ) (n : ℕ) := Real.sqrt (L^2*T/n)

lemma square_eq (ht : 0 < T) (z : Space) (u : Lifts n) :
    square L T n z (∑ i, u i) = (scale L T n * projected z u)^2/2 := by
  rw [square,component_eq,mul_pow,scale,Real.sq_sqrt (by positivity),rate]
  ring

lemma factor_eq (hl : 0 < L) (ht : 0 < T) (hn : 0 < n) (hz : ‖z‖ = 1) :
    n * (1/T) * ‖z‖^2/L^2 * scale L T n ^ 2 = 1 := by
  rw [scale,Real.sq_sqrt (by positivity),hz]
  field_simp

end Bulk.Gust

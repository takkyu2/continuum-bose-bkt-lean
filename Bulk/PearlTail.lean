module

public import Bulk.PearlIntegral

/-! # Second differences sandwich a step at every threshold, including the endpoints -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pearl
open MeasureTheory Set Classical Half
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {n : ℕ} {x y z t a b c ε η δ h d L T A : ℝ}


def tail (z x : ℝ) := if z < x then (1:ℝ) else 0

def bump (z h x : ℝ) := hinge z x + (-2)*hinge (z+h) x + hinge (z+2*h) x

lemma sandwich (hh : 0 < h) (x z : ℝ) :
    2*h^2 * tail (z+2*h) x ≤ bump z h x ∧ bump z h x ≤ 2*h^2 * tail z x := by
  unfold bump hinge excess tail
  rcases le_or_gt x z with a|a
  · have b : x ≤ z+h := by linarith
    have c : x ≤ z+2*h := by linarith
    simp [a,b,c,not_lt.mpr c,not_lt.mpr a]
  rw [ite_eq_left a,max_eq_right (sub_nonneg.mpr a.le)]
  rcases le_or_gt x (z+h) with b|b
  · have c : x ≤ z+2*h := by linarith
    rw [ite_eq_right (not_lt.mpr c),max_eq_left (sub_nonpos.mpr b),max_eq_left (sub_nonpos.mpr c)]
    constructor
    · linarith [sq_nonneg (x-z)]
    linarith [pow_le_pow_left₀ (sub_nonneg.mpr a.le) (show x-z ≤ h by linarith) 2, sq_nonneg h]
  rw [max_eq_right (sub_nonneg.mpr b.le)]
  rcases le_or_gt x (z+2*h) with c|c
  · rw [ite_eq_right (not_lt.mpr c),max_eq_left (sub_nonpos.mpr c)]
    constructor
    · linarith [pow_le_pow_left₀ (show 0 ≤ z+2*h-x by linarith)
        (show z+2*h-x ≤ h by linarith) 2,sq_nonneg h]
    linarith [sq_nonneg (z+2*h-x)]
  rw [ite_eq_left c,max_eq_right (sub_nonneg.mpr c.le)]
  constructor <;> linarith

lemma mean_tail (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : ℝ) :
    0 ≤ mean v L T n (tail z) ∧ mean v L T n (tail z) ≤ 1 := by
  constructor
  · rw [← mean_const hv hL hT n 0]
    exact mean_mono hv hL hT fun x => by unfold tail;split <;> norm_num
  rw [← mean_const hv hL hT n 1]
  exact mean_mono hv hL hT fun x => by unfold tail;split <;> norm_num

lemma bump_error (hd : Dominated v L T n δ)
    (hl : 1/2-δ ≤ mean v L T n (fun t => t)) (hh : 0 < h)
    (hz : 0 ≤ z) (hz' : z+2*h ≤ 1) :
    |mean v L T n (bump z h) - 2*h^2*(1-z-h)| ≤ 48*δ := by
  have h₀ := abs_le.mp (squared_error hd hl hz (by linarith))
  have h₁ := abs_le.mp (squared_error hd hl (z:=z+h) (by linarith) (by linarith))
  have h₂ := abs_le.mp (squared_error hd hl (by linarith) hz')
  unfold bump
  rw [mean_add,mean_add,mean_scale]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma tail_bounds (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hd : Dominated v L T n δ) (hl : 1/2-δ ≤ mean v L T n (fun t => t))
    (hh : 0 < h) (herr : 48*δ ≤ 2*h^2*h) (hz : 0 ≤ z) (hz' : z+2*h ≤ 1) :
    1-z-2*h ≤ mean v L T n (tail z) ∧ mean v L T n (tail (z+2*h)) ≤ 1-z := by
  have h1 := mean_mono (n:=n) hv hL hT (f:=fun x => 2*h^2 * tail (z+2*h) x)
    (g:=bump z h) fun x => (sandwich hh x z).1
  have h2 := mean_mono (n:=n) hv hL hT (f:=bump z h)
    (g:=fun x => 2*h^2 * tail z x) fun x => (sandwich hh x z).2
  rw [mean_scale] at h1 h2
  have he := abs_le.mp (bump_error hd hl hh hz hz')
  constructor <;> apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*h^2) <;> linarith

lemma tail_error (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hd : Dominated v L T n δ) (hl : 1/2-δ ≤ mean v L T n (fun t => t))
    (hh : 0 < h) (herr : 48*δ ≤ 2*h^2*h) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    |mean v L T n (tail z) - (1-z)| ≤ 2*h := by
  have hb := mean_tail hv hL hT n z
  refine abs_le.mpr ⟨?_,?_⟩
  · by_cases h' : z+2*h ≤ 1
    · linarith [(tail_bounds hv hL hT hd hl hh herr hz h').1]
    linarith
  by_cases h' : 2*h ≤ z
  · have h1 := (tail_bounds hv hL hT hd hl hh herr (sub_nonneg.mpr h') (by linarith)).2
    rw [sub_add_cancel] at h1
    linarith
  linarith

end Bulk.Pearl

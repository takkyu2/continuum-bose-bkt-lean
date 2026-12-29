module

public import Bulk.ActivityShield

/-! # Paying for a rare large conditional contact -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Activity

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.Expansion



def allowance (q : ℝ) := q/6 * Real.log (1+q/4)

def slope (q D : ℝ) := (1+q/4)*(4/q*D)*Real.exp (4/q*D*2)

def rare (q D : ℝ) := min (q/4) (allowance q) / slope q D

variable {q b D : ℝ}

lemma allowance_pos (hq : 0 < q) : 0 < allowance q := by
  unfold allowance
  exact mul_pos (by positivity) (Real.log_pos (by linarith))

lemma slope_pos (hq : 0 < q) (hd : 0 < D) : 0 < slope q D := by
  unfold slope;positivity

lemma rare_pos (hq : 0 < q) (hd : 0 < D) : 0 < rare q D := by
  exact div_pos (lt_min (by positivity) (allowance_pos hq)) (slope_pos hq hd)

lemma budget_mean (hq : 0 < q) (hd : 0 < D) (hb : b ≤ rare q D) :
    slope q D * b ≤ q/4 ∧ slope q D * b ≤ allowance q := by
  rw [rare,le_div_iff₀ (slope_pos hq hd),mul_comm,le_min_iff] at hb
  exact hb

lemma exp_chord {x a : ℝ} (hn : 0 ≤ x) (hp : x ≤ a) :
    Real.exp x ≤ 1 + x * Real.exp a := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at he
  linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hp) hn]

lemma budget_cost (hq : 0 < q) (hq1 : q ≤ 1/2) (hd : 0 < D)
    (hb : 0 ≤ b) (hb' : b ≤ 2) :
    Real.exp (2/q * ((1+q/4)*(allowance q+D*b)+allowance q)) ≤
      1+q/4+slope q D*b := by
  have hc : 2/q * (3*allowance q) = Real.log (1+q/4) := by
    unfold allowance
    field_simp
    <;> ring
  have h0 := allowance_pos hq
  have hw : (1+q/4)*(allowance q+D*b)+allowance q ≤ 3*allowance q + 2*(D*b) := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1+q/4 ≤ 2 by linarith)
      (show 0 ≤ allowance q+D*b by positivity)]
  have hx := exp_chord (by positivity : 0 ≤ 4/q*D*b)
    (mul_le_mul_of_nonneg_left hb' (by positivity))
  refine le_trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2/q))) ?_
  rw [mul_add,hc,show 2/q*(2*(D*b)) = 4/q*D*b by ring,Real.exp_add,
    Real.exp_log (by positivity)]
  unfold slope
  linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 1+q/4)]

end Bulk.Activity

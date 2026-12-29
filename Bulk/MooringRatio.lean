module

public import Bulk.MooringMax

/-! # Log-convex trace ratios with a bounded number of removed factors -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Mooring
open MeasureTheory Finset
open scoped ENNReal Nat
open Chessboard RareArms Brook
variable {μ : Measure Space} [SigmaFinite μ] {A B : Ker μ}
    {x y z o : Space} {f : Space → ℝ≥0∞}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V W C D E : ℝ≥0∞}
    {v : Space → ℝ≥0∞}


structure Budget (A : Ker μ) (C : ℝ≥0∞) : Prop where
  sym : star A = A
  fin : ∀ n, 0 < n → zed A n ≠ ∞
  one : 1 ≤ C
  small : zed A 1 ≤ C
  low : 1 ≤ C*zed A 2

lemma Budget.step (h : Budget A C) (hn : 0 < n) : zed A n ≤ C^2*zed A (n+1) := by
  refine (le_mul_of_one_le_left' h.low).trans ?_
  rw [mul_assoc, mul_comm (zed A 2)]
  have hs := Brook.ratio_one h.sym h.fin one_pos hn
  rw [mul_comm (zed A 2)] at hs
  refine (mul_le_mul_right hs _).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_left (mul_le_mul_right h.small _) _

lemma Budget.extend (h : Budget A C) (hn : 0 < n) (l : ℕ) :
    zed A n ≤ C^(2*l) * zed A (n+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    refine ih.trans ((mul_le_mul_right (h.step (show 0 < n+l by omega)) _).trans_eq ?_)
    rw [← mul_assoc,← pow_add,mul_add,mul_one,add_assoc]

lemma Budget.recover (h : Budget A C) (hi : 0 < i) (hj : i ≤ j) (hl : j ≤ i+l) :
    zed A i ≤ C^(2*l)*zed A j := by
  refine (h.extend hi (j-i)).trans ?_
  rw [Nat.add_sub_of_le hj]
  exact mul_le_mul_left (pow_le_pow_right₀ h.one (by omega)) _

lemma Budget.fuse (h : Budget A C) (hi : 0 < i) (hj : 0 < j) :
    zed A i * zed A j ≤ C * zed A (i+j-1) := by
  have hh := Brook.shift h.sym h.fin (i:=1) one_pos hj (i-1)
  rw [show 1+(i-1) = i by omega,show j+(i-1) = i+j-1 by omega] at hh
  exact hh.trans (mul_le_mul_left h.small _)

lemma Budget.single (h : Budget A C) (hr : 6 ≤ r) (hi : i ≤ r) (hl : r ≤ i+4) :
    scale A i ≤ C^11 * zed A r := by
  have hp : 0 < i := by omega
  rw [scale,ite_eq_right hp.ne']
  exact (h.recover hp hi hl).trans (mul_le_mul_left
    (pow_le_pow_right₀ h.one (by norm_num)) _)

lemma Budget.two (h : Budget A C) (hr : 6 ≤ r) (hi : i+j ≤ r) (hl : r ≤ i+j+4) :
    scale A i * scale A j ≤ C^11 * zed A r := by
  rcases i.eq_zero_or_pos with hi'|hi'
  · rw [hi',scale,ite_eq_left rfl,one_mul];exact h.single hr (by omega) (by omega)
  rcases j.eq_zero_or_pos with hj'|hj'
  · rw [hj',show scale A 0 = 1 by simp [scale],mul_one];exact h.single hr (by omega) (by omega)
  rw [scale,scale,ite_eq_right hi'.ne',ite_eq_right hj'.ne']
  refine (h.fuse hi' hj').trans ((mul_le_mul_right (h.recover
    (show 0 < i+j-1 by omega) (by omega : i+j-1 ≤ r) (by omega : r ≤ i+j-1+5)) _).trans_eq ?_)
  rw [← mul_assoc,← pow_succ']

end Bulk.Mooring

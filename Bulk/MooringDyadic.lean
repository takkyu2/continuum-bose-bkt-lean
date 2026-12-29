module

public import Bulk.MooringPad

/-! # A dyadic trace lower bound with no per-block loss beyond the mean -/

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


lemma Pad.square (h : Pad A f V) (hA : star A = A) (hV : 0 < V) (hV' : V ≠ ∞)
    (hu : U*V ≤ sumAll A) :
    U^2*V ≤ sumAll (A*A) := by
  apply (ENNReal.mul_le_mul_iff_right hV.ne' hV').mp
  refine le_trans (le_of_eq ?_) ((pow_le_pow_left' hu 2).trans (h.amplify hA))
  ring

lemma Pad.base (h : Pad A f V) (hA : star A = A) (hV : 0 < V) (hV' : V ≠ ∞)
    (hu : U*V ≤ sumAll A) :
    U^2 ≤ trace (A*A) := by
  apply (ENNReal.mul_le_mul_iff_right hV.ne' hV').mp
  rw [mul_comm V]
  exact (h.square hA hV hV' hu).trans (h.close hA)

lemma Pad.powers (h : Pad A f V) (n : ℕ) : Pad (run A n) f V := by
  unfold run
  cases n-1 with
  | zero => exact h
  | succ i => exact h.mul (pw A i)

lemma dyadic (h : Pad A f V) (hA : star A = A) (hV : 0 < V) (hV' : V ≠ ∞)
    (hu : U*V ≤ sumAll A) (i : ℕ) :
    U^(2^i)*V ≤ sumAll (run A (2^i)) := by
  induction i with
  | zero => rw [pow_zero,pow_one];exact hu
  | succ i ih =>
    have hi : 0 < 2^i := by positivity
    rw [pow_succ,pow_mul,mul_two,run_add A hi hi]
    exact (h.powers _).square (star_pw hA _) hV hV' ih

theorem floor (h : Pad A f V) (hA : star A = A) (hV : 0 < V) (hV' : V ≠ ∞)
    (hu : U*V ≤ sumAll A) (i : ℕ) :
    U^(2*2^i) ≤ zed A (2^i) := by
  have hi : 0 < 2^i := by positivity
  rw [zed,two_mul,run_add A hi hi,← mul_two,pow_mul]
  exact (h.powers _).base (star_pw hA _) hV hV' (dyadic h hA hV hV' hu i)

end Bulk.Mooring

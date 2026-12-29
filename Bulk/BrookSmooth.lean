module

public import Bulk.BrookPower

/-! # A diagonal smoothing estimate with a loss of two short intervals -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}

lemma smooth_diag (hA : star A = A) (hp : 0 < p) (hn : 0 < n) (x : Space) :
    (run A (2*(p+n))).1 x x ≤ (run A (2*p)).1 x x * zed A n := by
  rw [two_mul (p+n),run_add _ (by omega) (by omega),Chessboard.mul_apply,zed,trace,
    ← lintegral_const_mul _ (show Measurable (fun z => (run A (2*n)).1 z z) from
      (run A _).measurable_comp measurable_id measurable_id)]
  refine lintegral_mono fun y => ?_
  rw [run_symm hA _ y x,← sq]
  exact point_square hA hp hn x y

lemma smooth (hA : star A = A) (hp : 0 < p) (hn : 0 < n)
    (hu : ∀ x, (run A (2*p)).1 x x ≤ U) (x y : Space) :
    (run A (2*(p+n))).1 x y ≤ U * zed A n := by
  have hh (z : Space) := (smooth_diag hA hp hn z).trans (mul_le_mul_left (hu z) _)
  apply Chessboard.le_of_pow_le_pow (show 2 ≠ 0 by decide)
  rw [two_mul (p+n)]
  exact (point_square hA (show 0 < p+n by omega) (by omega) x y).trans ((mul_le_mul' (hh _) (hh _)).trans_eq (sq _).symm)

end Bulk.Brook

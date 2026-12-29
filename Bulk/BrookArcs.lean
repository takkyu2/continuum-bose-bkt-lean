module

public import Bulk.BrookRatio

/-! # Smoothing one or both arcs of the loop -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}
variable (f : Fit p s h)
include f

lemma Fit.smooth (o : Space) (hn : p < n) (x y : Space) :
    (run (path o s h) (2*n)).1 x y ≤ ENNReal.ofReal (heat s 0) * zed (path o s h) (n-p) := by
  have hu (z : Space) := path_peak o s f.step (show 0 < 2*p by have := f.steps;omega) z z
  push_cast at hu
  rw [f.time] at hu
  have he := Brook.smooth (path_star o s h) f.steps (show 0 < n-p by omega) hu x y
  rwa [Nat.add_sub_of_le hn.le] at he

lemma Fit.diag (o : Space) (hn : 2*p ≤ n) (x y : Space) :
    (run (path o s h) (2*n)).1 x y ≤ ENNReal.ofReal (heat s 0) *
      (ENNReal.ofReal G ^ 2 * zed (path o s h) n) := by
  have hp := f.steps
  have he := f.ratio o (show p ≤ n-p by omega) (show p ≤ 7*p by omega)
  rw [Nat.sub_add_cancel (by omega : p ≤ n)] at he
  exact (f.smooth o (by omega) x y).trans (mul_le_mul_right he _)

lemma Fit.both (o : Space) (hi : 2*p ≤ i) (hj : 2*p ≤ j) :
    zed (path o s h) (i-p) * zed (path o s h) (j-p) ≤
      ENNReal.ofReal G ^ 3 * zed (path o s h) (i+j) := by
  have hp := f.steps
  have hl := shift (path_star o s h) (path_fin o s f.step) hp
    (show p ≤ j-p by omega) (i-2*p)
  rw [show p+(i-2*p) = i-p by omega] at hl
  have hr := f.ratio o (show p ≤ j-p+(i-2*p) by omega) (show 3*p ≤ 7*p by omega)
  rw [show j-p+(i-2*p)+3*p = i+j by omega] at hr
  exact hl.trans ((mul_le_mul' (f.high o) hr).trans_eq (by ring))

end Bulk.Brook

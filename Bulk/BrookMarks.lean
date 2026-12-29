module

public import Bulk.BrookArcs

/-! # Two marked positions on a loop of arbitrary length above the diffusion scale -/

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

lemma Fit.near (o : Space) (hi : 0 < i) (hi' : i ≤ 2*p) (hn : 4*p ≤ i+j)
    (x y : Space) :
    (run (path o s h) (2*i)).1 x y * (run (path o s h) (2*j)).1 y x ≤
      ENNReal.ofReal G ^ 3 * zed (path o s h) (i+j) * ENNReal.ofReal (heat s 0) *
      ENNReal.ofReal (heat (2*(i:ℝ)*h) 0) := by
  have hp := f.steps
  have hl := path_peak o s f.step (show 0 < 2*i by omega) x y
  push_cast at hl
  have hr := f.ratio o (show p ≤ j-p by omega) (show i+p ≤ 7*p by omega)
  rw [show j-p+(i+p) = i+j by omega] at hr
  have hg : ENNReal.ofReal G ^ 2 ≤ ENNReal.ofReal G ^ 3 := by
    rw [pow_succ _ 2];exact le_mul_of_one_le_right' (ENNReal.one_le_ofReal.mpr G_one)
  exact (mul_le_mul' hl ((f.smooth o (by omega) y x).trans
    (mul_le_mul_right (hr.trans (mul_le_mul_left hg _)) _))).trans_eq (by ring)

lemma Fit.marks (o : Space) (hi : 0 < i) (hj : 0 < j) (hn : 4*p ≤ i+j) (x y : Space) :
    (run (path o s h) (2*i)).1 x y * (run (path o s h) (2*j)).1 y x ≤
      ENNReal.ofReal G ^ 3 * zed (path o s h) (i+j) * ENNReal.ofReal (heat s 0) *
      (ENNReal.ofReal (heat (2*(i:ℝ)*h) 0) + ENNReal.ofReal (heat (2*(j:ℝ)*h) 0) +
        ENNReal.ofReal (heat s 0)) := by
  rcases le_total i (2*p) with h|h
  · exact (f.near o hi h hn x y).trans (mul_le_mul_right
      (le_add_right (le_add_right le_rfl)) _)
  rcases le_total j (2*p) with h'|h'
  · have he := f.near o hj h' (show 4*p ≤ j+i by omega) y x
    rw [mul_comm ((run _ _).1 y x),add_comm j] at he
    exact he.trans (mul_le_mul_right (le_add_right (le_add_left le_rfl)) _)
  have hp := f.steps
  refine (mul_le_mul' (f.smooth o (by omega : p < i) x y)
    (f.smooth o (by omega : p < j) y x)).trans ?_
  rw [mul_mul_mul_comm]
  refine le_trans ?_ (mul_le_mul_right (le_add_left le_rfl) _)
  exact (mul_le_mul_right (f.both o h h') _).trans_eq (by ring)

end Bulk.Brook

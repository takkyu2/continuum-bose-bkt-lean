module

public import Bulk.BrookSeparate
public import Bulk.BrookMarks

/-! # A confined free cycle written as a single closed walk -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}
open BoseGas2D.Gas (links pairSum)
open BoseGas2D.Gas.LoopBounds

def loop (h : ℝ) (j k : ℕ) :=
  links (blockKernel (walk h) (m:=j+1)) (finRotate k)

def law (o : Space) (s : ℝ) (j k : ℕ) :=
  Measure.pi fun _ : Fin k => legs (room s o) j

instance (o : Space) (s : ℝ) (j k : ℕ) : IsFiniteMeasure (law o s j k) :=
  by unfold law;infer_instance

lemma position (o : Space) (s h : ℝ) (a : Fin k) (i : Fin (j+1))
    {F : Space → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ w, loop h j k w * F (w a i) ∂law o s j k) =
      ∫⁻ x, F x * (run (path o s h) (k*(j+1))).1 x x ∂room s o := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_ne_zero (show k ≠ 0 by have := a.isLt;omega) (Nat.succ_ne_zero j))
  unfold law loop legs
  rw [lintegral_links_blocks (walk h) hd.symm (fun w => F (w a i))]
  have he := one_mark (path o s h) (Fin.cast hd (finProdFinEquiv (a,i))) hf
  conv_rhs => rw [hd]
  exact he

lemma mass (o : Space) (s h : ℝ) (j : ℕ) (hk : 0 < k) (he : j+1 = 2*r) :
    (∫⁻ w, loop h j k w ∂law o s j k) = zed (path o s h) (k*r) := by
  have hi := position o s h (⟨0,hk⟩ : Fin k) (0 : Fin (j+1)) (F:=fun _ => 1) measurable_const
  simp only [one_mul,mul_one,show k*(j+1) = 2*(k*r) by rw [he];ring] at hi
  exact hi

end Bulk.Brook

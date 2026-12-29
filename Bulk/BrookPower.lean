module

public import Bulk.RareArmsAlgebra
public import Bulk.CoveWalk

/-! # Even powers of a symmetric kernel and their traces -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}

def run (A : Ker μ) (n : ℕ) := pw A (n-1)
def zed (A : Ker μ) (n : ℕ) := trace (run A (2*n))

lemma run_add (A : Ker μ) (hn : 0 < n) (hm : 0 < m) :
    run A (n+m) = run A n * run A m := by
  rw [run,run,run,pw_mul]
  congr 1;omega

lemma run_symm (hA : star A = A) (n : ℕ) (x y : Space) :
    (run A n).1 x y = (run A n).1 y x := by
  have he : star (run A n) = run A n := star_pw hA _
  rw [← star_apply _ y x,he]

lemma point_square (hA : star A = A) (hp : 0 < p) (hn : 0 < n) (x y : Space) :
    (run A (p+n)).1 x y ^ 2 ≤ (run A (2*p)).1 x x * (run A (2*n)).1 y y := by
  rw [two_mul,two_mul,run_add _ hp hp,run_add _ hn hn,run_add _ hp hn,Chessboard.mul_apply,Chessboard.mul_apply,Chessboard.mul_apply]
  have hx : Measurable fun z => (run A p).1 x z :=
    (run A p).measurable_comp measurable_const measurable_id
  have hy : Measurable fun z => (run A n).1 z y :=
    (run A n).measurable_comp measurable_id measurable_const
  refine (sq_lintegral_mul_le μ hx hy).trans_eq ?_
  apply congrArg₂ (· * ·)
  · exact lintegral_congr fun z => congrArg ((run A p).1 x z * ·) (run_symm hA _ _ _)
  · exact lintegral_congr fun z => congrArg (· * (run A n).1 z y) (run_symm hA _ _ _)

lemma zed_middle (hA : star A = A) (hn : 0 < n) :
    zed A (n+1) ^ 2 ≤ zed A n * zed A (n+2) := by
  have he := trace_mul_sq_le (run A n) (run A (n+2))
  have hs : ∀ i, star (run A i) = run A i := fun i => star_pw hA _
  rw [hs,hs,← run_add A hn (by omega),← run_add A hn hn,← run_add A (show 0 < n+2 by omega)
    (by omega),show n+(n+2) = 2*(n+1) by omega,← two_mul,← two_mul] at he
  exact he

end Bulk.Brook

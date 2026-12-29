module

public import Bulk.ShiftExpand
public import Bulk.ShiftWindow
public import Bulk.ShiftCubic

/-! # Coordinate box formula for payoffs on cubic data -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open Finset Classical
open Bulk.Cubic

def code (z : Space) (w : Fin 3 → ℤ) : ℝ := ∑ a, z a * w a

def atIndex (z : Space) (t : ℝ) (i j k : ℕ) := t + k*z 2 + j*z 1 + i*z 0

def box (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :=
  ∑ k ∈ range (n+1), coin n k * ∑ j ∈ range (n+1), coin n j *
    ∑ i ∈ range (n+1), coin n i * f i j k

lemma roll_box {n : ℕ} (z : Space) (p : ℝ → ℝ) (g : (Vertex n → ℤ) → ℝ) (u : ℕ) (x : Data n) :
    roll3 (stepAt n z) u (fun y => p (y.1 - g y.2)) x =
    box u (fun i j k => p (atIndex z (x.1 - g x.2) i j k)) := by
  unfold roll3 box
  simp_rw [flip_expansion]
  refine sum_congr rfl (fun k _ => congrArg (_ * ·) (sum_congr rfl (fun j _ =>
    congrArg (_ * ·) (sum_congr rfl (fun i _ => congrArg (_ * ·) (congrArg p ?_))))))
  simp [stepAt,atIndex,nsmul_eq_mul]
  ring

end Bulk.RelayShift

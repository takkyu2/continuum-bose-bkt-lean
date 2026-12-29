module

public import Bulk.BrookTwo

/-! # Equal phases on two distinct legs have integer cyclic separations -/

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

def legs (μ : Measure Space) (j : ℕ) := Measure.pi fun _ : Fin (j+1) => μ

instance (μ : Measure Space) [IsFiniteMeasure μ] (j : ℕ) :
    IsFiniteMeasure (legs μ j) := by unfold legs;infer_instance

lemma separated (A : Ker μ) (a b : Fin k) (hab : a < b) (i : Fin (j+1))
    (F : Space → Space → ℝ≥0∞) (hf : Measurable (Function.uncurry F)) :
    (∫⁻ w, links (blockKernel A.1) (finRotate k) w * F (w a i) (w b i)
      ∂(Measure.pi fun _ => legs μ j)) =
    ∫⁻ x, ∫⁻ y, (run A ((b.val-a.val)*(j+1))).1 x y *
      (F x y * (run A ((k-(b.val-a.val))*(j+1))).1 y x) ∂μ ∂μ := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_ne_zero (show k ≠ 0 by omega) (Nat.succ_ne_zero j))
  let u : Fin (n+1) := Fin.cast hn (finProdFinEquiv (a,i))
  let z : Fin (n+1) := Fin.cast hn (finProdFinEquiv (b,i))
  have hu : u.val = i.val + (j+1)*a.val := rfl
  have hz : z.val = i.val + (j+1)*b.val := rfl
  have hd : u.val + (j+1) ≤ z.val := by
    rw [hu,hz,add_assoc,← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hab) _
  have hr : z.val + (j+1) ≤ u.val + (n+1) := by
    change k * (j+1) = n+1 at hn
    rw [hu,hz,← hn,add_assoc,add_assoc,← Nat.mul_succ, Nat.mul_comm k]
    have hb := Nat.mul_le_mul_left (j+1) b.isLt
    omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show z.val - u.val ≠ 0 by omega)
  have hmn : m < n := by omega
  have he : (⟨m+1,by omega⟩ : Fin (n+1)) + u = z := by
    apply Fin.ext
    rw [Fin.val_add,Nat.mod_eq_of_lt (by simp only [Fin.val_mk]; omega)]
    simp only [Fin.val_mk]
    omega
  have rot := lintegral_links_rotate (ν := μ) A.1 u
    (fun w => F (w 0) (w ⟨m+1,by omega⟩))
  simp only [he,zero_add] at rot
  unfold legs
  rw [lintegral_links_blocks A.1 hn.symm (fun w => F (w a i) (w b i))]
  refine rot.trans ?_
  rw [two_marks A hmn F hf]
  have hfirst : m + 1 = (b.val-a.val)*(j+1) := by
    change z.val - u.val = m+1 at hm
    rw [← hm,hu,hz,Nat.add_sub_add_left,Nat.sub_mul,Nat.mul_comm b.val,Nat.mul_comm a.val]
  have hsecond : n-(m+1)+1 = (k-(b.val-a.val))*(j+1) := by
    rw [Nat.sub_mul,hn,← hfirst]
    omega
  rw [← hfirst,← hsecond]

end Bulk.Brook

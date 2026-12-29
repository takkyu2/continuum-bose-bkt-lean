module

public import Gas.Free

/-! # Joint positive definiteness after removing the Gaussian of the centre of mass -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Disk

open Limit Cut Analytic

variable {ρ L t : ℝ} {n : ℕ}

def cm (L t : ℝ) (n : ℕ) := n*t/L^2

def response (ρ L t : ℝ) (n : ℕ) (b : Plane) : ℝ :=
  Real.exp (-(cm L t n * ‖b‖^2)) * ∑' g : Move n, wt ρ L t g * Real.exp (projected b g.shift)

theorem response_eq (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (b : Plane) :
    response ρ L t n b = (translated ρ L t n (drift (L⁻¹ • b) t)).toReal := by
  have h := (total_moment hρ hL ht n b 1).2
  simp only [one_mul,one_pow,mul_one,one_smul] at h
  rw [response,h,← mul_assoc,← Real.exp_add,cm]
  rw [show -((n:ℝ)*t/L^2 * ‖b‖^2)+n*t*‖b‖^2/L^2 = 0 by ring,Real.exp_zero,one_mul]

theorem response_pos {ι : Type} [Fintype ι] (hρ : 1 ≤ ρ) (hL : 0 < L)
    (ht : 0 < t) (n : ℕ) (a : ι → ℝ) (x : ι → Plane) :
    0 ≤ ∑ i, ∑ j, a i * a j * response ρ L t n (x i - x j) := by
  simp_rw [response_eq hρ hL ht,smul_sub]
  exact trans_plane hρ hL ht n a (fun i => L⁻¹ • x i)

def shiftDiff (f : Plane → ℝ) (z b : Plane) (s : ℝ) : ℝ :=
  2*f (s • z) - f (s • z + b) - f (s • z + -b)

theorem response_shiftDiff (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t)
    (n : ℕ) (z b : Plane) : Positive (shiftDiff (response ρ L t n) z b) := by
  intro ι _ a x
  let y (i : ι) := x i • z
  have H := response_pos hρ hL ht n (Sum.elim a fun i => -a i)
    (Sum.elim y fun i => y i + b)
  simp only [Form,shiftDiff,add_zero,sub_smul]
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    sub_add_cancel,add_sub_right_comm,sub_add_eq_sub_sub,
    mul_neg,neg_mul,Finset.sum_neg_distrib,Finset.sum_add_distrib] at H
  simp only [y, ← sub_eq_add_neg] at H
  simp only [mul_sub,Finset.sum_sub_distrib,mul_left_comm (a _ * a _) 2,
    ← Finset.mul_sum, ← sub_eq_add_neg]
  linarith

end BoseGas2D.Gas.Disk

module

public import Bulk.WindShift
public import Gas.TiltLaplace

/-! # Real shifts of the total winding, compensated and projected on the twist direction -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Nat

namespace Bulk.Winding
open Limit Cut Bulk.Vector BoseGas2D.Gas.Analytic

variable {v : Space → ℝ≥0∞} {L t : ℝ} {n : ℕ}

def tiltWt (v : Space → ℝ≥0∞) (L t : ℝ) (b : Space) (g : Move n) :=
  Real.exp (-(cm L t n * ‖b‖^2)) * (wt v L t g * Real.exp (projected b g.shift))

def off (r : ℝ) (b z : Space) := 2*r*∑ i, z i * b i

def tiltVar (L t : ℝ) (b z : Space) (g : Move n) :=
  projected z g.shift - off (cm L t n) b z

lemma square_exp (s r : ℝ) (z b : Space) :
    -(s * ‖r • z + b‖^2) = -(s * ‖z‖^2)*r^2 - (s * ‖b‖^2) - r*off s b z := by
  simp only [off,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,Fin.sum_univ_three,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma project_add (r : ℝ) (b z : Space) (g : Move n) :
    projected (r • z + b) g.shift = r*projected z g.shift + projected b g.shift := by
  simp only [projected,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Fin.sum_univ_three]
  ring

theorem tilt_product (v : Space → ℝ≥0∞) (L t : ℝ) (n : ℕ) (z b : Space) (r : ℝ) (g : Move n) :
    tiltWt v L t b g * Real.exp (r * tiltVar L t b z g) =
    Real.exp (-(cm L t n * ‖b‖^2) - r*off (cm L t n) b z) *
      (wt v L t g * Real.exp (projected (r • z + b) g.shift)) := by
  rw [tiltWt,tiltVar,mul_sub,sub_eq_add_neg (r * _),sub_eq_add_neg (-(_ * _)),
    project_add,Real.exp_add,Real.exp_add,Real.exp_add]
  ring

theorem tiltWt_summable (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (b : Space) :
    Summable (tiltWt v L t b (n := n)) := by
  have h := (total_moment hv hL ht n b 1).1
  simp only [one_mul] at h
  exact h.mul_left _

def law (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (z b : Space) : Tilt (Move n) where
  w := tiltWt v L t b
  X := tiltVar L t b z
  pos g := mul_nonneg (Real.exp_pos _).le (mul_nonneg (wt_pos hv L ht g) (Real.exp_pos _).le)
  summable r := by
    have h := (total_moment hv hL ht n (r • z+b) 1).1
    simp only [one_mul] at h
    simp_rw [tilt_product]
    exact h.mul_left _

theorem law_eq (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (z b : Space) (s : ℝ) :
    (law hv hL ht n z b).ray (cm L t n * ‖z‖^2) s = compensated v L t n (s • z + b) := by
  simp only [Tilt.ray,law,tilt_product,compensated,square_exp]
  rw [tsum_mul_left, ← mul_assoc,← Real.exp_add]
  congr 2
  ring

def shifted (v : Space → ℝ≥0∞) (L t : ℝ) (n : ℕ) (z b : Space) :=
  ∑' g : Move n, tiltWt v L t b g * Real.cos (tiltVar L t b z g)

theorem compare_shift (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (z b : Space) :
    shifted v L t n z b + shifted v L t n z (-b) ≤ 2 * char v L t n z 1 := by
  have hz : (law hv hL ht n z 0).cos = char v L t n z 1 := by
    simp [Tilt.cos,law,tiltWt,tiltVar,off,char,projected]
  rw [← hz]
  refine Tilt.compare_cos (law hv hL ht n z 0) (law hv hL ht n z b) (law hv hL ht n z (-b))
    (cm L t n * ‖z‖^2) ?_
  simp only [law_eq,add_zero]
  exact compensated_shiftDiff hv hL ht n z b

end Bulk.Winding

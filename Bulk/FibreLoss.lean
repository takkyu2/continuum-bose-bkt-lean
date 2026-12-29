module

public import Bulk.FibreDyadic

/-! # Positive differences of two-leg kernels at a specified winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


variable {E : Cover n} {b : ℝ≥0∞}

def remainder (b : ℝ≥0∞) (U G : Cover n) : Cover n :=
  ⟨fun X Y => b * U.1 X Y - G.1 X Y, (U.2.const_mul b).sub G.2⟩

lemma remain_per (hg : Periodic L G) (hu : Periodic L U) :
    Periodic L (remainder b U G) := by
  intro u X Y
  simp only [remainder,hg u,hu u]

lemma remain_star (hg : star G = G) (hu : star U = U) :
    star (remainder b U G) = remainder b U G := by
  refine Ker.ext fun X Y => ?_
  rw [star_apply]
  simp only [remainder,← star_apply U X Y,← star_apply G X Y,hg,hu]

def Dominates (G U : Cover n) (b : ℝ≥0∞) := ∀ X Y, G.1 X Y ≤ b * U.1 X Y

def Split (E G U : Cover n) (b : ℝ≥0∞) := ∀ X Y, E.1 X Y + G.1 X Y = b * U.1 X Y

def Saves (E G U : Cover n) (b : ℝ≥0∞) := ∀ X Y, E.1 X Y + G.1 X Y ≤ b * U.1 X Y

lemma Dominates.sq (h : Dominates G U b) : Dominates (G*G) (U*U) (b^2) := by
  intro X Y
  have hm : Measurable (fun Z => U.1 X Z * U.1 Z Y) :=
    (U.measurable_comp measurable_const measurable_id).mul
      (U.measurable_comp measurable_id measurable_const)
  rw [Chessboard.mul_apply,Chessboard.mul_apply,← lintegral_const_mul _ hm]
  exact lintegral_mono fun Z => by
    rw [pow_two,mul_mul_mul_comm b b]
    exact mul_le_mul' (h X Z) (h Z Y)

lemma Dominates.remain (h : Dominates G U b) : Split (remainder b U G) G U b :=
  fun X Y => tsub_add_cancel_of_le (h X Y)

lemma Split.sq (h : Split E G U b) : Saves (E*E) (G*G) (U*U) (b^2) := by
  intro X Y
  have hm (A : Cover n) : Measurable (fun Z => A.1 X Z * A.1 Z Y) :=
    (A.measurable_comp measurable_const measurable_id).mul
      (A.measurable_comp measurable_id measurable_const)
  simp only [Chessboard.mul_apply]
  rw [← lintegral_const_mul _ (hm U),← lintegral_add_left (hm E)]
  refine lintegral_mono fun Z => ?_
  rw [pow_two,mul_mul_mul_comm b b,← h,← h,add_mul,mul_add,mul_add]
  exact add_le_add (le_add_right le_rfl) (le_add_left le_rfl)

lemma Split.right (h : Split E G U b) (R : Cover n) : Split (E*R) (G*R) (U*R) b := by
  intro X Y
  have hm (A : Cover n) : Measurable (fun Z => A.1 X Z * R.1 Z Y) :=
    (A.measurable_comp measurable_const measurable_id).mul
      (R.measurable_comp measurable_id measurable_const)
  simp only [Chessboard.mul_apply]
  rw [← lintegral_const_mul _ (hm U),← lintegral_add_left (hm E)]
  exact lintegral_congr fun Z => by rw [← add_mul,h,mul_assoc]

lemma Saves.right (h : Saves E G U b) (R : Cover n) : Saves (E*R) (G*R) (U*R) b := by
  intro X Y
  have hm (A : Cover n) : Measurable (fun Z => A.1 X Z * R.1 Z Y) :=
    (A.measurable_comp measurable_const measurable_id).mul
      (R.measurable_comp measurable_id measurable_const)
  simp only [Chessboard.mul_apply]
  rw [← lintegral_const_mul _ (hm U),← lintegral_add_left (hm E)]
  exact lintegral_mono fun Z => by rw [← add_mul,← mul_assoc];exact mul_le_mul_left (h X Z) _

end Bulk.Half.Fibre

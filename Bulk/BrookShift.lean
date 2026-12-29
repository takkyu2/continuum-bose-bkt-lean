module

public import Bulk.BrookPower

/-! # Transferring time from the shorter trace to the longer one -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}

lemma ratio_one (hA : star A = A) (hf : ∀ n, 0 < n → zed A n ≠ ∞)
    (hi : 0 < i) (hj : i ≤ j) :
    zed A (i+1)*zed A j ≤ zed A i*zed A (j+1) := by
  induction j, hj using Nat.le_induction with
  | base => exact (mul_comm _ _).le
  | succ j hj ih =>
    have hj' := hi.trans_le hj
    have h := zed_middle hA hj'
    by_cases hz : zed A j = 0
    · rw [hz,zero_mul] at h
      have hz' := sq_eq_zero_iff.mp (nonpos_iff_eq_zero.mp h)
      rw [hz',mul_zero];exact zero_le
    apply (ENNReal.mul_le_mul_iff_right hz (hf j hj')).mp
    rw [mul_left_comm (zed A j),← mul_assoc]
    refine (mul_le_mul_left (by rw [mul_comm (zed A (j+1))]; exact ih :
      zed A (i+1)*zed A j ≤ zed A (j+1)*zed A i) (zed A (j+1))).trans ?_
    rw [mul_right_comm,← sq]
    exact (mul_le_mul_left h _).trans_eq (by ring)

lemma shift (hA : star A = A) (hf : ∀ n, 0 < n → zed A n ≠ ∞)
    (hi : 0 < i) (hj : i ≤ j) (l : ℕ) :
    zed A (i+l)*zed A j ≤ zed A i*zed A (j+l) := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [← add_assoc,← add_assoc]
    have hh := ratio_one hA hf (show 0 < i+l by omega) (show i+l ≤ j+l by omega)
    by_cases hz : zed A (j+l) = 0
    · rw [hz,mul_zero] at ih
      rcases mul_eq_zero.mp (nonpos_iff_eq_zero.mp ih) with hz'|hz'
      · have he := zed_middle hA (show 0 < i+l by omega)
        rw [hz',zero_mul] at he
        rw [sq_eq_zero_iff.mp (nonpos_iff_eq_zero.mp he),zero_mul];exact zero_le
      rw [hz',mul_zero];exact zero_le
    apply (ENNReal.mul_le_mul_iff_right hz (hf _ (by omega))).mp
    calc
      _ = zed A (i+l+1)*zed A (j+l)*zed A j := by ring
      _ ≤ (zed A (i+l)*zed A (j+l+1))*zed A j := mul_le_mul_left hh _
      _ = zed A (i+l)*zed A j*zed A (j+l+1) := by ring
      _ ≤ _ := (mul_le_mul_left ih _).trans_eq (by ring)

end Bulk.Brook

module

public import Bulk.FibreChain

/-! # A trace inequality comparing a nonzero winding with two zero windings -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


lemma off (hL : 0 < L) (hg : Periodic L G) (hr : Periodic L R) (w : Wind) :
    mass L w (star G * R) = ∑' x, tr (star (slice L G x) * slice L R (w+x)) := by
  rw [mul_mass hL (per_star hg) hr,← (Equiv.neg Wind).tsum_eq]
  simp [star_slice hg]

lemma sq_root (z : ℝ≥0∞) : (z ^ (1/2:ℝ))^2 = z := by
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

lemma cs (hL : 0 < L) (hg : Periodic L G) (hr : Periodic L R) (w : Wind) :
    mass L w (star G * R)^2 ≤ mass L 0 (star G * G) * mass L 0 (star R * R) := by
  let F (A : Cover n) (x) := tr (star (slice L A x) * slice L A x)
  have hu := Cut.tsum_sqrt_mul_le (F G) (fun x => F R (w+x))
  rw [off hL hg hr,off hL hg hg,off hL hr hr]
  simp only [zero_add]
  calc
    _ ≤ (∑' x, (F G x * F R (w+x)) ^ (1/2:ℝ))^2 := by
      refine pow_le_pow_left₀ (by positivity) (tsum_le_tsum fun x => ?_) _
      apply Chessboard.le_of_pow_le_pow (by decide : (2:ℕ) ≠ 0)
      rw [sq_root]
      exact tr_cs _ _
    _ ≤ _ := by
      refine (pow_le_pow_left₀ (by positivity) hu 2).trans_eq ?_
      rw [sq_root]
      exact congrArg ((∑' g, F G g) * ·) ((Equiv.addLeft w).tsum_eq (F R))

end Bulk.Half.Fibre

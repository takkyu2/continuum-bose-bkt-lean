module

public import Bulk.LaneGraph

/-! # A uniform part of each allowed entry -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lane
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}


def share (s C A H : ℝ) := min (reward s C A H / 4) 1

lemma share_pos (s C A H : ℝ) : 0 < share s C A H :=
  lt_min (div_pos (reward_pos ..) (by norm_num)) zero_lt_one

def capMass (h : ℝ) (a : ℕ) := ENNReal.ofReal (crest (duration h a))

def value (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r s H : ℝ) (l : ℕ)
    (E : Paths m j) (x y : Space) :=
  if Link L h r s H (k+1) E x y then lump ha v L h r l E x y * (capMass h a)⁻¹ else 0

lemma restore (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (hh : 0 < h) (l : ℕ)
    (he : Link L h r s H (k+1) E x y) :
    capMass h a * value ha v L h r s H l E x y = lump ha v L h r l E x y := by
  rw [value,ite_eq_left he,mul_left_comm,capMass,ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr (crest_pos (duration_pos hh _))).ne' ENNReal.ofReal_ne_top,mul_one]

lemma ceiling (F : Fit ha v C R L h r s A H) (l : ℕ) (E : Paths m j) (x y : Space) :
    value ha v L h r s H l E x y ≤ 1 := by
  unfold value
  split
  · refine (mul_le_mul_left (lump_upper ha v F.step F.box r l E x y) _).trans ?_
    exact le_of_eq (ENNReal.mul_inv_cancel
      (ENNReal.ofReal_pos.mpr (crest_pos (duration_pos F.step _))).ne' ENNReal.ofReal_ne_top)
  exact bot_le

lemma floor_value (F : Fit ha v C R L h r s A H) (l : ℕ)
    (he : Link L h r s H (k+1) E x y) :
    ENNReal.ofReal (4*share s C A H) ≤ value ha v L h r s H l E x y := by
  have hc := crest_pos (duration_pos F.step a)
  have hr : 4*share s C A H ≤ reward s C A H := by
    linarith [show share s C A H ≤ reward s C A H / 4 from min_le_left ..]
  rw [value,ite_eq_left he]
  refine le_trans (ENNReal.ofReal_le_ofReal hr) ?_
  have hm := F.bound he l
  rw [ENNReal.ofReal_mul (reward_pos ..).le] at hm
  refine le_trans (le_of_eq ?_) (mul_le_mul_left hm (capMass h a)⁻¹)
  rw [mul_assoc,capMass,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top,mul_one]

end Bulk.Lane

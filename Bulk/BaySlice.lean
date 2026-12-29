module

public import Bulk.CoveAbsorb
public import Bulk.GapTime

/-! # A single insertion on the bridge with arbitrary endpoints -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}

def start (h : ℝ) (i : Fin j) := ((i:ℕ)+1:ℝ)*h
def finish (h : ℝ) (i : Fin j) := ((j:ℝ)-(i:ℕ))*h
def duration (h : ℝ) (j : ℕ) := ((j:ℝ)+1)*h
def spread (s t : ℝ) := s*t/(s+t)
def center (s t : ℝ) (p q : Space) := (s+t)⁻¹ • (t • p + s • q)

lemma time_add (h : ℝ) (i : Fin j) : start h i + finish h i = duration h j := by
  unfold start finish duration; ring

lemma start_pos (hh : 0 < h) (i : Fin j) : 0 < start h i := by unfold start; positivity

lemma finish_pos (hh : 0 < h) (i : Fin j) : 0 < finish h i := by
  rw [finish,← Gap.rev_time]; positivity

lemma spread_pos (hs : 0 < s) (ht : 0 < t) : 0 < spread s t := by unfold spread; positivity

lemma spread_lower (hs : 0 < s) (ht : 0 < t) : min s t / 2 ≤ spread s t := by
  rw [spread,le_div_iff₀ (by positivity)]
  rcases le_total s t with h|h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

lemma split_walk (hs : 0 < s) (ht : 0 < t) (p q y : Space) :
    walk s p y * walk t y q =
      walk (s+t) p q * walk (spread s t) (center s t p q) y := by
  simp only [walk,spread,center,← ENNReal.ofReal_mul (Unfold.heat_nonneg hs _),
    Unfold.heat_mul_heat hs ht,ENNReal.ofReal_mul (Unfold.heat_nonneg (add_pos hs ht) _)]

def slice (h : ℝ) (p q : Space) (i : Fin j) (F : Space → ℝ≥0∞) :=
  armIntegral h p q fun w => F (w i.succ)

theorem slice_eq (hh : 0 < h) (p q : Space) (i : Fin j) (hF : Measurable F) :
    slice h p q i F = walk (duration h j) p q *
      ∫⁻ y, walk (spread (start h i) (finish h i))
        (center (start h i) (finish h i) p q) y * F y := by
  rw [slice,DefectBound.armIntegral_apply hh p q hF]
  change (∫⁻ y, walk (start h i) p y * walk (finish h i) y q * F y) = _
  simp_rw [split_walk (start_pos hh i) (finish_pos hh i),time_add,mul_assoc]
  rw [lintegral_const_mul' _ _ (walk_fin _ _ _)]

end Bulk.Bay

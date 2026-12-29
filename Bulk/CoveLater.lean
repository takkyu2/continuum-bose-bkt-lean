module

public import Bulk.CoveHit

/-! # The sum of one-hit insertions before the last free step -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

def later (v : Space → ℝ≥0∞) (h : ℝ) (j : ℕ) : Field :=
  fun p q y => ∑ i ∈ range j, pour (((i+1:ℕ):ℝ)*h) (hit v (((j-i:ℕ):ℝ)*h)) p q y

def allHits (v : Space → ℝ≥0∞) (h : ℝ) (j : ℕ) : Field :=
  fun p q y => hit v (((j+1:ℕ):ℝ)*h) p q y + later v h j p q y

lemma later_track (hv : IsRepulsive v) (h : ℝ) (j : ℕ) : Track (later v h j) := by
  unfold Track later
  exact Finset.measurable_sum _ fun i _ => (hit_track hv _).pour _

lemma all_track (hv : IsRepulsive v) (h : ℝ) (j : ℕ) : Track (allHits v h j) :=
  Measurable.add (hit_track hv _) (later_track hv h j)

lemma timing (h : ℝ) (hi : i < j) :
    ((i+1:ℕ):ℝ)*h + ((j-i:ℕ):ℝ)*h = ((j+1:ℕ):ℝ)*h := by
  rw [← add_mul,← Nat.cast_add,show i+1+(j-i) = j+1 by omega]

lemma later_cap (hv : IsRepulsive v) (hc : Cover v A) (hh : 0 < h) (j : ℕ) (p q y : Space) :
    ENNReal.ofReal h * later v h j p q y ≤
      ENNReal.ofReal (8*A) * walk (((j+1:ℕ):ℝ)*h) p y := by
  have ha := hc.pos
  rw [later,mul_sum]
  have hu := total_cost hh j
  let F (i : ℕ) := h / profile (((i+1:ℕ):ℝ)*h)
  have hF (i : ℕ) : 0 ≤ F i := div_nonneg hh.le (profile_pos (by positivity)).le
  have h₁ : (∑ i ∈ range j, F i) * (4*A) ≤ 8*A := by
    have he : ∑ i ∈ range j, F i ≤ 2 := hu.trans (sub_le_self _ (by positivity))
    nlinarith
  refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₁) _)
  rw [ENNReal.ofReal_mul (sum_nonneg (fun i _ => hF i)),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hF i),sum_mul,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  have hd : 0 < ((j-i:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hb := hit_bound hv hc (show 0 < ((i+1:ℕ):ℝ)*h by positivity) (mul_pos hd hh) p q y
  rw [timing h hi'] at hb
  refine (mul_le_mul_right hb _).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul hh.le,← ENNReal.ofReal_mul (hF _)]
  unfold F
  ring_nf

end Bulk.Cove

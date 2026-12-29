module

public import Bulk.CoveLater

/-! # The integral of all possible adjacent collisions along an open chain -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

lemma all_trace (hv : IsRepulsive v) (hh : 0 < h) (j : ℕ) (p : Space) :
    (∫⁻ y, allHits v h j p y y) = ((j+1:ℕ):ℝ≥0∞) * impact v (((j+1:ℕ):ℝ)*h) := by
  have hm (s : ℝ) : Measurable fun y => hit v s p y y :=
    (hit_track hv _).at_points measurable_const measurable_id measurable_id
  have hu (i : ℕ) : Measurable fun y =>
      pour (((i+1:ℕ):ℝ)*h) (hit v (((j-i:ℕ):ℝ)*h)) p y y :=
    ((hit_track hv _).pour _).at_points measurable_const measurable_id measurable_id
  simp only [allHits,later]
  rw [lintegral_add_left (hm _),impact_at,lintegral_finsetSum _ (fun i _ => hu i)]
  have h₀ (i : ℕ) (hi : i ∈ range j) :
      (∫⁻ y, pour (((i+1:ℕ):ℝ)*h) (hit v (((j-i:ℕ):ℝ)*h)) p y y) =
      impact v (((j+1:ℕ):ℝ)*h) := by
    have hi' := mem_range.mp hi
    have hd : 0 < ((j-i:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hit_trace hv (by positivity) (by positivity),timing h hi']
  rw [sum_congr rfl h₀,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,add_mul,one_mul,add_comm,Nat.cast_succ,add_mul,one_mul]

end Bulk.Cove

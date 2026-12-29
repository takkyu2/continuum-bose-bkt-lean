module

public import Bulk.CoveCap
public import Bulk.CoveBath

/-! # A single hit at a specified time between two full steps -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

def hit (v : Space → ℝ≥0∞) (s : ℝ) : Field :=
  fun p q y => walk s p y * v (q-p)

lemma hit_track (hv : IsRepulsive v) (s : ℝ) : Track (hit v s) := by
  have := hv.measurable
  unfold Track hit
  fun_prop

lemma hit_bound (hv : IsRepulsive v) (hc : Cover v A) (ht : 0 < t) (hs : 0 < s)
    (p q y : Space) :
    pour t (hit v s) p q y ≤ ENNReal.ofReal (4*A/profile t) * walk (t+s) p y := by
  rw [← walk_join ht hs,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,pour]
  refine lintegral_mono fun a => ?_
  unfold hit
  simp_rw [mul_left_comm (walk t q _) (walk s a y)]
  rw [lintegral_const_mul' _ _ (walk_fin _ _ _),← mul_assoc,mul_comm _ (walk t p a * _)]
  exact mul_le_mul_right (smooth hv hc ht q a) _

def impact (v : Space → ℝ≥0∞) (t : ℝ) := ∫⁻ b, walk t 0 b * v b

lemma impact_at (v : Space → ℝ≥0∞) (t : ℝ) (p : Space) :
    (∫⁻ b, hit v t p b b) = impact v t := by
  simp only [impact,hit,walk,sub_zero]
  exact lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (Bulk.heat t x) * v x) p

lemma hit_trace (hv : IsRepulsive v) (ht : 0 < t) (hs : 0 < s) (p : Space) :
    (∫⁻ y, pour t (hit v s) p y y) = impact v (t+s) := by
  have hm := hv.measurable
  have aux (a : Space) :
      (∫⁻ y, ∫⁻ b, walk t y b * hit v s a b y) = impact v (t+s) := by
    rw [lintegral_lintegral_swap (by unfold hit; fun_prop),← impact_at v _ a]
    refine lintegral_congr fun b => ?_
    simp_rw [hit,← mul_assoc]
    rw [lintegral_mul_const _ (by fun_prop)]
    simp_rw [mul_comm (walk t _ _)]
    rw [walk_join hs ht,add_comm t s]
  unfold pour
  rw [lintegral_lintegral_swap (by unfold hit; fun_prop)]
  simp_rw [lintegral_const_mul' _ _ (walk_fin _ _ _),aux]
  rw [lintegral_mul_const _ (by fun_prop),walk_int ht,one_mul]

end Bulk.Cove

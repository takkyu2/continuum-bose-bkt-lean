module

public import Bulk.FibreLoss

/-! # Charging the error of the enlarged propagator to the zero sector -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}
variable {E : Cover n} {b : ℝ≥0∞}

lemma Split.trace (h : Split E G U b) (L : ℝ) (w : Wind) :
    mass L w E + mass L w G = b * mass L w U := by
  have hm (A : Cover n) (π : Perm (Fin n)) :
      Measurable fun X => (slice L A w).1 X (X ∘ π) :=
    (slice L A w).measurable_comp measurable_id (measurable_relabel π measurable_id)
  unfold mass tr
  rw [← mul_add,mul_left_comm b,← sum_add_distrib]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [← lintegral_add_left (hm E π),← lintegral_const_mul _ (hm U π)]
  refine lintegral_congr fun X => ?_
  simp only [slice,← tsum_add,← ENNReal.tsum_mul_left]
  exact tsum_congr fun u => by rw [← add_mul,h,mul_assoc]

lemma Saves.trace (h : Saves E G U b) (L : ℝ) (w : Wind) :
    mass L w E + mass L w G ≤ b * mass L w U := by
  have hm (A : Cover n) (π : Perm (Fin n)) :
      Measurable fun X => (slice L A w).1 X (X ∘ π) :=
    (slice L A w).measurable_comp measurable_id (measurable_relabel π measurable_id)
  unfold mass tr
  rw [← mul_add,mul_left_comm b,← sum_add_distrib]
  refine mul_le_mul_right ?_ _
  rw [mul_sum]
  refine sum_le_sum fun π _ => ?_
  rw [← lintegral_add_left (hm E π),← lintegral_const_mul _ (hm U π)]
  refine lintegral_mono fun X => ?_
  simp only [slice,← tsum_add,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun u => by rw [← add_mul,← mul_assoc]; exact mul_le_mul_left (h _ _) _


lemma one_cost (hL : 0 < L) (hgp : Periodic L G) (hup : Periodic L U)
    (hg : Invariant G) (hgs : star G = G) (hu : star U = U) (q : ℕ) {b : ℝ≥0∞}
    (h : mass L 0 (dyadicPow (q+2) U) ≤ b ^ (2^(q+1)) * mass L 0 (dyadicPow (q+2) G)) :
    mass L 0 (U*U*rest q G) ≤ b * mass L 0 (dyadicPow (q+2) G) := by
  have hn := Nat.one_le_two_pow (n:=q+1)
  apply Chessboard.le_of_pow_le_pow (show (2:ℕ)^(q+1) ≠ 0 by omega)
  refine (short hL hgp hup hg hgs hu q).trans ((mul_le_mul_left h _).trans (le_of_eq ?_))
  rw [mul_pow,mul_assoc,← pow_succ',Nat.sub_add_cancel hn]

end Bulk.Half.Fibre

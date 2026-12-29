module

public import Bulk.CabinStep

/-! # A single observation on the torus bridge -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)


lemma at_time (hL : 0 < L) (hh : 0 < h) (x y : Space)
    (i : Fin (j+1)) (hi : 0 < i.val) {F : Space → ℝ≥0∞} (hf : Measurable F) :
    bridge L h x y (fun w => F (w i)) =
    ∫⁻ z in cell L, hop L (phase h i) x z * (hop L (duration h j - phase h i) z y * F z) := by
  induction j generalizing x with
  | zero => omega
  | succ j ih =>
    cases i using Fin.cases with
    | zero => simp at hi
    | succ i =>
      rw [shift _ _ _ _ (show Measurable fun w : Leg j => F (w i) by fun_prop)]
      have hp : phase h i.succ = h + phase h i := by simp [phase];ring
      have he : duration h (j+1) - phase h i.succ = duration h j - phase h i := by
        rw [hp];unfold duration;push_cast;ring
      rw [he,hp]
      by_cases hi' : i.val = 0
      · have hz : i = 0 := Fin.ext hi'
        subst i
        simp_rw [zero hL hh _ _ _ hf,show phase h (0 : Fin (j+1)) = 0 by simp [phase],
          sub_zero,add_zero]
      have ht : 0 < phase h i := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi') hh
      have hf' : Measurable fun z => hop L (duration h j - phase h i) z y * F z := by fun_prop
      have he' (t : Space) : Measurable fun z => hop L (phase h i) t z *
          (hop L (duration h j - phase h i) z y * F z) := by fun_prop
      simp_rw [ih _ i (Nat.pos_of_ne_zero hi'),← lintegral_const_mul _ (he' _)]
      simp_rw [← mul_assoc _ _ (hop L (duration h j - phase h i) _ _ * _)]
      rw [lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_congr fun z => ?_
      rw [lintegral_mul_const _ (by fun_prop),lintegral_hop_mul_hop hL hh ht]

end Bulk.Cabin

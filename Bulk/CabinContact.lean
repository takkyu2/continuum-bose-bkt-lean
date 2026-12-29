module

public import Bulk.CabinPair

/-! # Self contact at any two distinct mesh points -/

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


lemma contact (hv : Measurable v) (g : Guard v C R) (hh : 0 < h)
    (hl : 2*√(duration h j) < L) (x y : Space) (l : ℕ)
    (i w : Fin (j+1)) (hi : i.val < w.val) :
    bridge L h x y (fun P => potential v L l (P i) (P w)) ≤
      ENNReal.ofReal (C*crest (phase h w - phase h i)) *
        hop L (1+(duration h j-(phase h w - phase h i))) x y := by
  induction j generalizing x with
  | zero => omega
  | succ j ih =>
    cases i using Fin.cases with
    | zero =>
      rw [show phase h (0 : Fin (j+1+1)) = 0 by simp [phase],sub_zero]
      exact contact_zero hv g hh hl x y l w hi
    | succ i =>
      cases w using Fin.cases with
      | zero => simp at hi
      | succ w =>
        have ha : Measurable (fun P : Leg j => potential v L l (P i) (P w)) :=
          Anchor.apply₂ (potential_meas hv L l) (by fun_prop) (by fun_prop)
        have hl' : 0 < L := lt_of_le_of_lt (by positivity) hl
        have he : duration h (j+1) = h+duration h j := by unfold duration;push_cast;ring
        have hs : 2*√(duration h j) < L := by
          apply lt_of_le_of_lt _ hl
          rw [he];gcongr;linarith
        have ht : 0 < 1 + (duration h j - (phase h w - phase h i)) := by
          linarith [phase_nn hh i,short_phase hh w]
        rw [shift _ _ _ _ ha,show phase h w.succ - phase h i.succ = phase h w - phase h i by
          simp [phase];ring,he,show 1+(h+duration h j - (phase h w - phase h i)) =
            h+(1+(duration h j - (phase h w - phase h i))) by ring,
          ← lintegral_hop_mul_hop hl' hh ht,← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_mono fun z => ?_
        rw [mul_left_comm]
        exact mul_le_mul_right (ih hs z i w (by simpa using hi)) _

end Bulk.Cabin

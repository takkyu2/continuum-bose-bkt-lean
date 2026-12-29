module

public import Bulk.CabinPair
public import Bulk.CabinFree

/-! # Heat domination from the nearer endpoint -/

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


lemma both (hL : 0 < L) (hh : 0 < h) (hs : 0 < s)
    (hl : 2*√s < L) (ht : s ≤ duration h a / 2)
    (i : Fin (a+1)) (x y : Space) (hu : 0 < u) (z : Space) :
    bridge L h x y (fun P => hop L u (P i) z) ≤ ENNReal.ofReal (crest s) *
      hop L (min (phase h i) (duration h a - phase h i) + u)
        (if phase h i ≤ duration h a - phase h i then x else y) z := by
  by_cases hi : i.val = 0
  · have he : i = 0 := Fin.ext hi
    subst i
    have ht' := duration_pos hh a
    rw [zero hL hh x y a (F:=fun p => hop L u p z) (by fun_prop),
      show phase h (0 : Fin (a+1)) = 0 by simp [phase],sub_zero,min_eq_left ht'.le,
      ite_eq_left ht'.le,zero_add]
    exact mul_le_mul_left (cap hl hs (by linarith) x y) _
  have ha : 0 < phase h i := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) hh
  have hb := sub_pos.mpr (short_phase hh i)
  rw [at_time hL hh x y _ (Nat.pos_of_ne_zero hi) (F:=fun p => hop L u p z) (by fun_prop)]
  by_cases hh' : phase h i ≤ duration h a - phase h i
  · rw [min_eq_left hh',ite_eq_left hh',← lintegral_hop_mul_hop hL ha hu,
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun p => ?_
    rw [mul_left_comm (ENNReal.ofReal _)]
    exact mul_le_mul_right (mul_le_mul_left (cap hl hs (by linarith) p y) _) _
  rw [min_eq_right (le_of_not_ge hh'),ite_eq_right hh',← lintegral_hop_mul_hop hL hb hu,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun p => ?_
  rw [Inward.swap L (duration h a - phase h i) p y]
  exact mul_le_mul_left (cap hl hs (by linarith) x p) _

lemma smooth (ha : a+1 = (k+1)*(j+1)) (hh : 0 < h) (hs : 0 < s)
    (hl : 2*√s < L) (ht : s ≤ duration h a / 2) (x y : Space) :
    Smooth L h (crest s) x y (free ha L h x y) := by
  intro i v u hu z
  have hL : 0 < L := lt_trans (by positivity) hl
  rw [free_eq _ _ _ _ _ (by fun_prop)]
  have he := both hL hh hs hl ht (index ha i v) x y hu z
  rw [stamp,total ha] at he
  exact he

end Bulk.Cabin

module

public import Bulk.CabinPoint

/-! # Self contact costs one factor for each complementary arc -/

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


def crest (t : ℝ) := Packing.K / (√t)^3

lemma crest_pos (ht : 0 < t) : 0 < crest t := by have := Packing.K_pos;unfold crest;positivity

lemma cap (hL : 2*√t < L) (ht : 0 < t) (hu : t ≤ u) (x y : Space) :
    hop L u x y ≤ ENNReal.ofReal (crest t) := by
  have hl : 0 < L := lt_trans (by positivity) hL
  exact (hop_le hl (ht.trans_le hu) _ _).trans
    ((pheat_zero_anti hl ht hu).trans (Inward.top ht hL))

lemma short_phase (hh : 0 < h) (i : Fin (j+1)) : phase h i < duration h j :=
  mul_lt_mul_of_pos_right (by exact_mod_cast i.isLt) hh

lemma first_value (L h : ℝ) (x y : Space) (i : Fin (j+1)) (F : Space → Space → ℝ≥0∞)
    (hf : Measurable (Function.uncurry F)) :
    bridge L h x y (fun w => F (w 0) (w i)) =
      bridge L h x y (fun w => F x (w i)) := by
  have h₁ : Measurable fun w : Leg j => LoopBounds.arc L h h y w * F (w 0) (w i) :=
    Measurable.mul (by fun_prop) (Anchor.apply₂ hf (by fun_prop) (by fun_prop))
  have h₂ : Measurable fun w : Leg j => LoopBounds.arc L h h y w * F x (w i) :=
    Measurable.mul (by fun_prop) (Anchor.apply₂ hf (by fun_prop) (by fun_prop))
  unfold bridge
  rw [Canal.start x L h₁,Canal.start x L h₂]
  simp only [Fin.cons_zero]

lemma weigh {a b c d e : ℝ≥0∞} (ha : a ≤ d) (hb : b ≤ e*c) (F : ℝ≥0∞) :
    a * (F * b) ≤ e*d * (c*F) := by
  refine (mul_le_mul_left ha _).trans ((mul_le_mul_right (mul_le_mul_right hb F) d).trans ?_)
  exact le_of_eq (by ac_rfl)

lemma contact_zero (hv : Measurable v) (g : Guard v C R) (hh : 0 < h)
    (hl : 2*√(duration h j) < L) (x y : Space) (l : ℕ)
    (i : Fin (j+1)) (hi : 0 < i.val) :
    bridge L h x y (fun w => potential v L l (w 0) (w i)) ≤
      ENNReal.ofReal (C*crest (phase h i)) * hop L (1+(duration h j-phase h i)) x y := by
  have hl' : 0 < L := lt_of_le_of_lt (by positivity) hl
  have hf : Measurable (fun z => potential v L l x z) :=
    Anchor.apply₂ (potential_meas hv L l) measurable_const measurable_id
  have he := first_value L h x y i (potential v L l) (potential_meas hv L l)
  have ht : 0 < phase h i := mul_pos (by exact_mod_cast hi) hh
  have hu := short_phase hh i
  rw [he,at_time hl' hh _ _ _ hi hf,← lintegral_hop_mul_hop hl' one_pos (sub_pos.mpr hu),
    ← lintegral_const_mul _ (by fun_prop),ENNReal.ofReal_mul g.pos.le]
  refine lintegral_mono fun z => ?_
  have hm : 2 * √(phase h i) < L :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu.le) (by norm_num : (0:ℝ) ≤ 2)).trans_lt hl
  exact weigh (cap hm ht le_rfl x z) (g.bound L l x z) _

end Bulk.Cabin

module

public import Bulk.CabinGap
public import Bulk.CabinNear

/-! # Cost of a pair of legs at the same phase -/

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


def tab (C β t : ℝ) := C*(crest t*(units/(√β)^3))

lemma tab_pos (hc : 0 < C) (hb : 0 < β) (ht : 0 < t) : 0 < tab C β t := by
  have := units_pos;have := crest_pos ht; unfold tab;positivity

lemma single (ha : a+1 = (k+1)*(j+1)) (hv : Measurable v) (g : Guard v C R)
    (hh : 0 < h) (hl : 2*√(duration h a) < L) (x y : Space) (l : ℕ)
    {i w : Fin (k+1)} (hi : i < w) (u : Fin (j+1)) :
    (∫⁻ P, potential v L l (P i u) (P w u) ∂free ha L h x y) ≤
      ENNReal.ofReal (tab C (duration h j) (duration h a) * row i w) := by
  have hi' : i.val < w.val := hi
  have hf : Measurable fun P : Paths (k+1) j => potential v L l (P i u) (P w u) :=
    Anchor.apply₂ (potential_meas hv L l) (by fun_prop) (by fun_prop)
  have hm : (index ha i u).val < (index ha w u).val := by
    by_contra! hl'
    have hh' := show phase h (index ha w u) ≤ phase h (index ha i u) from
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl') hh.le
    rw [stamp,stamp] at hh'
    unfold ago at hh'
    linarith only [hh',mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hi') (duration_pos hh j)]
  have hs : 0 < phase h (index ha w u) - phase h (index ha i u) :=
    sub_pos.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast hm) hh)
  have hs' : phase h (index ha w u) - phase h (index ha i u) < duration h a :=
    by linarith [short_phase hh (index ha w u),phase_nn hh (index ha i u)]
  have hb := duration_pos hh j
  have hr := returning hb hi
  rw [← total ha] at hr
  rw [free_eq _ _ _ _ _ hf]
  refine (contact hv g hh hl x y l _ _ hm).trans ?_
  let s := phase h (index ha w u)-phase h (index ha i u)
  have he : 2*√(duration h a - s) < L := by
    apply lt_of_le_of_lt _ hl;gcongr;exact sub_le_self _ hs.le
  have hc := crest_pos hs
  refine (mul_le_mul_right (cap he (sub_pos.mpr hs') (by linarith : duration h a-s ≤ 1+(duration h a-s)) x y) _).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg g.pos.le hc.le)]
  apply ENNReal.ofReal_le_ofReal
  have hm' : s = w.val*duration h j - i.val*duration h j := by
    unfold s;rw [stamp,stamp]; unfold ago; ring
  change C * crest s * crest (duration h a - s) ≤ _
  rw [hm',mul_assoc,tab,mul_assoc C]
  exact mul_le_mul_of_nonneg_left hr g.pos.le

end Bulk.Cabin

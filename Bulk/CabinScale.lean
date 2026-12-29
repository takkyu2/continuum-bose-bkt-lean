module

public import Bulk.CabinExterior

/-! # Scaling the two energy bounds by the free heat height -/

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


lemma half_crest (ht : 0 < t) : crest (t/2) ≤ 8 * crest t := by
  have hh : √t/2 ≤ √(t/2) := by
    apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
    rw [div_pow,Real.sq_sqrt ht.le];linarith
  have hk := Packing.K_pos
  unfold crest
  calc
    _ ≤ Packing.K / (√t/2)^3 := by gcongr
    _ = _ := by field_simp;ring

lemma budget_bound (hc : 0 < C) (hb : 0 < β) (ht : 0 < t)
    (hn : (n:ℝ)/√β ≤ A) :
    budget C β t n ≤ (C*units*Arc.rate*A)*crest t := by
  have hu := units_pos
  have hr := Arc.rate_pos
  have h := crest_pos ht
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn
    (show 0 ≤ C*units*Arc.rate by positivity)) h.le)
  unfold budget tab
  rw [pow_succ, Real.sq_sqrt hb.le]
  field_simp

def allowance (C A H : ℝ) := C*units*Arc.rate*A + C*8*(H+H)

lemma allowance_nn (hc : 0 < C) (ha : 0 ≤ A) (hh : 0 ≤ H) : 0 ≤ allowance C A H := by
  have := units_pos;have := Arc.rate_pos;unfold allowance;positivity

lemma fees (hc : 0 < C) (hb : 0 < β) (ht : 0 < t)
    (hn : (n:ℝ)/√β ≤ A) {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hx' : X ≤ H) (hy' : Y ≤ H) :
    budget C β t n + C*crest (t/2)*(X+Y) ≤ allowance C A H * crest t := by
  rw [allowance,add_mul]
  refine add_le_add (budget_bound hc hb ht hn) ?_
  have hh := half_crest ht
  have hp := crest_pos (show 0 < t/2 by positivity)
  have h := crest_pos ht
  have hu := hx.trans hx'
  calc
    _ ≤ C*(8*crest t)*(H+H) := by gcongr
    _ = _ := by ring

end Bulk.Cabin

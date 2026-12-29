module

public import Bulk.InwardBlur
public import Bulk.MastReach

/-! # Off-diagonal decay for smoothed pair interactions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inward
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Space} {g : Ω' → Space}

def root (t : ℝ) := 1/√(1+t)

def peak (t : ℝ) := Packing.K / (√(1+t))^3

lemma root_pos (ht : 0 ≤ t) : 0 < root t := by unfold root;positivity

lemma peak_pos (ht : 0 ≤ t) : 0 < peak t := by have := Packing.K_pos;unfold peak;positivity

lemma peak_eq (ht : 0 ≤ t) : (1+t)*peak t = Packing.K*root t := by
  have : 0 < √(1+t) := by positivity
  unfold peak root
  rw [pow_succ,Real.sq_sqrt (by positivity)]
  field_simp

lemma hop_peak (hL : 2*√(1+t) < L) (ht : 0 ≤ t) (hu : 1+t ≤ u) (x y : Space) :
    hop L u x y ≤ ENNReal.ofReal (peak t) := by
  have hl : 0 < L := by exact lt_trans (by positivity) hL
  have ht' : 0 < 1+t := by positivity
  exact (hop_le hl (ht'.trans_le hu) _ _).trans
    ((pheat_zero_anti hl ht' hu).trans (top ht' hL))

lemma penalty (ht : 0 < t) (hb : 0 < b) : Mast.penalty t b ≤ 32*t/b^2 := by
  have hh : b^2/(8*t) ≤ Real.exp (b^2/(8*t)) := by linarith [Real.add_one_le_exp (b^2/(8*t))]
  have he := one_div_le_one_div_of_le (by positivity) hh
  unfold Mast.penalty
  rw [Real.exp_neg,← one_div]
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by field_simp;ring)

lemma far (ht : 0 ≤ t) (hL : 2*√(1+t) < L) (hb : 0 < b)
    (hf : b ≤ torusNorm L (y-x)) :
    hop L (t+(t+1)) x y ≤ ENNReal.ofReal (64*Packing.K/b^2 * root t) := by
  have hu : 0 < t+(t+1) := by positivity
  have hh := (Mast.large hu hb.le hf).trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (penalty hu hb)) (hop_peak hL ht (by linarith) y x))
  refine hh.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    32*(t+(t+1))/b^2*peak t ≤ 32*(2*(1+t))/b^2*peak t := by have := peak_pos ht;gcongr;linarith
    _ = _ := by rw [show 32*(2*(1+t))/b^2*peak t = 64/b^2*((1+t)*peak t) by ring,peak_eq ht];ring

end Bulk.Inward

module

public import Bulk.CabinStay
public import Bulk.DiskArea

/-! # A uniform lower bound on the confined free kernel -/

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


def portion (s : ℝ) := Real.exp (-s^2 / 4)/(2*units)

lemma portion_pos (s : ℝ) : 0 < portion s := by have := units_pos;unfold portion;positivity

lemma reach (hL : 0 < L) (ht : 0 < t) (hxy : torusNorm L (y-x) ≤ s*√t) :
    ENNReal.ofReal (2*portion s * crest t) ≤ hop L t x y := by
  obtain ⟨u,hu⟩ := Soft.exists_torusNorm_eq hL (y-x)
  refine le_trans ?_ (ENNReal.le_tsum (f:=fun u => ENNReal.ofReal (Bulk.heat t (y-x+period L u))) u)
  apply ENNReal.ofReal_le_ofReal
  have he : (4*Real.pi*t)^(3/2:ℝ) = (√(4*Real.pi*t))^3 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)];norm_num
  have h : -s^2/4 ≤ -‖y-x+period L u‖^2/(4*t) := by
    rw [hu] at hxy
    have hs := pow_le_pow_left₀ (norm_nonneg _) hxy 2
    rw [mul_pow,Real.sq_sqrt ht.le] at hs
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h)
    (show 0 ≤ (4*Real.pi*t)^(-(3/2:ℝ)) by positivity))
  have hk := Packing.K_pos
  unfold portion units crest
  rw [Real.rpow_neg (by positivity),he,Real.sqrt_mul (show 0 ≤ 4*Real.pi by positivity)]
  field_simp

lemma stays (ha : a+1 = (k+1)*(j+1)) (hh : 0 < h) (hl : 2*√(duration h a) < L)
    (hd : 0 ≤ D) (hd' : Canal.rate D ≤ portion s)
    (hxy : torusNorm L (y-x) ≤ s*√(duration h a)) :
    ENNReal.ofReal (portion s*crest (duration h a)) ≤
      room ha L h (D*√(duration h a)) x y Set.univ := by
  have hL : 0 < L := lt_of_le_of_lt (by positivity) hl
  have hc := crest_pos (duration_pos hh a)
  have hp := portion_pos s
  apply (ENNReal.add_le_add_iff_right (show ENNReal.ofReal (portion s*crest (duration h a)) ≠ ∞ from
    ENNReal.ofReal_ne_top)).mp
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← two_mul,← mul_assoc]
  exact (reach hL (duration_pos hh a) hxy).trans ((lost ha hh hl hd x y).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hd' hc.le))))

end Bulk.Cabin

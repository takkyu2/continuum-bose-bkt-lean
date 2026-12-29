module

public import Bulk.CabinLeg

/-! # Self interaction of a free string, with a bound uniform in the mesh -/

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
open BoseGas2D.Gas (pairSum)

def budget (C β t : ℝ) (n : ℕ) := β * tab C β t * n * Arc.rate

lemma own (ha : a+1 = (k+1)*(j+1)) (hv : Measurable v) (g : Guard v C R)
    (hh : 0 < h) (hl : 2*√(duration h a) < L) (x y : Space) (l : ℕ) :
    (∫⁻ P, ENNReal.ofReal (pairSum (legEnergy v L h l) P) ∂free ha L h x y) ≤
      ENNReal.ofReal (budget C (duration h j) (duration h a) (k+1)) := by
  let F (i w : Fin (k+1)) (P : Paths (k+1) j) :=
    if i = w then 0 else legEnergy v L h l (P i) (P w)
  let D := duration h j * tab C (duration h j) (duration h a)
  have hd : 0 ≤ D := mul_nonneg (duration_pos hh _).le
    (tab_pos g.pos (duration_pos hh _) (duration_pos hh _)).le
  have hf (i w) : Measurable (F i w) := by
    unfold F
    split_ifs
    · exact measurable_const
    exact Anchor.apply₂ (measurable_legEnergy hv L h l j) (by fun_prop) (by fun_prop)
  have hn (i w P) : 0 ≤ F i w P := by
    unfold F;split_ifs
    · exact le_rfl
    exact legEnergy_nonneg _ _ hh.le _ _ _
  have hi (i w) : (∫⁻ P, ENNReal.ofReal (F i w P) ∂free ha L h x y) ≤
      ENNReal.ofReal (D * row i w) := by
    rcases lt_trichotomy i w with hi|hi|hi
    · simp only [F,ite_eq_right hi.ne];exact leg ha hv g hh hl x y l hi
    · simp [F,hi]
    have h : F i w = fun P => legEnergy v L h l (P w) (P i) := by
      funext P;unfold F;rw [ite_eq_right hi.ne',legEnergy_comm]
    rw [h]
    rw [row_swap]
    exact leg ha hv g hh hl x y l hi
  have he (i) : (∫⁻ P, ENNReal.ofReal (∑ w, F i w P) ∂free ha L h x y) ≤
      ENNReal.ofReal (D * Arc.rate) := by
    refine (summed (F i) (hf i) (hn i) (fun w => D * row i w)
      (fun w => mul_nonneg hd (row_nn _ _)) (hi i)).trans ?_
    rw [← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (row_sum i) hd)
  have hx := summed (μ:=free ha L h x y) (fun i P => ∑ w, F i w P)
    (fun i => Finset.measurable_sum _ fun w _ => hf i w) (fun i P => sum_nonneg fun w _ => hn i w P)
    (fun _ => D * Arc.rate) (fun _ => mul_nonneg hd Arc.rate_pos.le) he
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hx
  simp_rw [pairSum,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2⁻¹),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (by norm_num))).trans (hx.trans ?_)
  exact le_of_eq (congrArg ENNReal.ofReal (by unfold D budget;ring))

end Bulk.Cabin

module

public import Bulk.InwardRate

/-! # Removing the first mesh step of a pinned string -/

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


lemma first_step (L h : ℝ) (x y : Space) (w : Leg j) :
    LoopBounds.arc L h h y (Fin.cons x w : Leg (j+1)) =
      hop L h x (w 0) * LoopBounds.arc L h h y w := by
  unfold LoopBounds.arc LoopBounds.inner
  rw [Fin.prod_univ_succ,mul_assoc]
  simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,← Fin.succ_castSucc,← Fin.succ_last]

lemma zero (hL : 0 < L) (hh : 0 < h) (x y : Space) (j : ℕ)
    {F : Space → ℝ≥0∞} (hf : Measurable F) :
    bridge L h x y (fun w : Leg j => F (w 0)) = hop L (duration h j) x y * F x := by
  unfold bridge duration
  rw [Canal.start _ _ (by fun_prop)]
  simp only [Fin.cons_zero]
  rw [lintegral_mul_const _ (by fun_prop),lintegral_arc_cons hL hh hh]
  push_cast
  rw [add_mul,one_mul]

lemma shift (L h : ℝ) (x y : Space) {F : Leg j → ℝ≥0∞} (hf : Measurable F) :
    bridge L h x y (fun w : Leg (j+1) => F (fun i => w i.succ)) =
      ∫⁻ z in cell L, hop L h x z * bridge L h z y F := by
  unfold bridge
  rw [Canal.start _ _ (by fun_prop)]
  simp only [Fin.cons_succ,first_step,mul_assoc]
  rw [BoseGas2D.Gas.LoopBounds.lintegral_pi_succ (by fun_prop)]
  refine lintegral_congr fun z => ?_
  simp only [Fin.cons_zero]
  rw [lintegral_const_mul _ (by fun_prop),Canal.start _ _ (by fun_prop)]

end Bulk.Cabin

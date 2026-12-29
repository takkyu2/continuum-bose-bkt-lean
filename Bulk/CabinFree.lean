module

public import Bulk.CabinPoint

/-! # Measure of a string with both terminals fixed -/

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


def index (ha : a+1 = (k+1)*(j+1)) (i : Fin (k+1)) (u : Fin (j+1)) : Fin (a+1) :=
  finCongr ha.symm (finProdFinEquiv (i,u))

lemma stamp (ha : a+1 = (k+1)*(j+1)) (h : ℝ) (i : Fin (k+1)) (u : Fin (j+1)) :
    phase h (index ha i u) = ago (duration h j) (phase h u) i := by
  simp [phase,index,finProdFinEquiv_apply_val,ago,duration]
  ring

lemma total (ha : a+1 = (k+1)*(j+1)) (h : ℝ) :
    duration h a = ((k+1:ℕ):ℝ)*duration h j := by
  unfold duration
  rw [ha,Nat.cast_mul,mul_assoc]

def free (ha : a+1 = (k+1)*(j+1)) (L h : ℝ) (x y : Space) : Measure (Paths (k+1) j) :=
  Measure.map (blocks ha) ((pinned x L a).withDensity (LoopBounds.arc L h h y))

lemma free_eq (ha : a+1 = (k+1)*(j+1)) (L h : ℝ) (x y : Space)
    {F : Paths (k+1) j → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ P, F P ∂free ha L h x y) = bridge L h x y (fun w => F (blocks ha w)) := by
  rw [free,lintegral_map hf (blocks_meas ha),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (show Measurable (fun w => F (blocks ha w)) from hf.comp (blocks_meas ha))]
  rfl

lemma mass (ha : a+1 = (k+1)*(j+1)) (hL : 0 < L) (hh : 0 < h) (x y : Space) :
    free ha L h x y Set.univ = hop L (duration h a) x y := by
  have he := free_eq ha L h x y (F:=fun _ => 1) measurable_const
  rw [lintegral_one] at he
  exact he.trans (Canal.mass hL hh x y a)

end Bulk.Cabin

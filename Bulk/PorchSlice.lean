module

public import Bulk.PorchWeights
public import Bulk.PorchMix

/-! # The same spatial distribution at each phase, already at finite mesh -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Porch
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}
open BoseGas2D.Gas (pairSum pairSum_comp links lintegral_comp_relabel)
open BoseGas2D.Gas.LoopBounds (lintegral_pi_pi blockKernel blockNext)
open Harbor
open Cove Quay Basin


def slice (F : Vec Space n → ℝ≥0∞) (u : Fin (j+1)) (_ : Perm (Fin n)) (Y : Paths n j) :=
  F (fun i => Y i u)

lemma slice_meas {F : Vec Space n → ℝ≥0∞} (hf : Measurable F) (u : Fin (j+1)) (π : Perm (Fin n)) :
    Measurable (slice F u π) := hf.comp (f:=fun Y : Paths n j => fun i => Y i u) (by fun_prop)

lemma advance (hv : Measurable v) (L h : ℝ) (l : ℕ)
    {F : Vec Space n → ℝ≥0∞} (hf : Measurable F) (u : Fin j) :
    Anchor.grid v L h l n j (slice F u.succ) = Anchor.grid v L h l n j (slice F u.castSucc) := by
  have hm (w : Fin (j+1)) (π : Perm (Fin n)) : Measurable (fun Y : Paths n j =>
      slice F w π Y * Harbor.full v L h l π Y) :=
    (slice_meas hf w π).mul (Harbor.full_meas hv _ _ _ _ _)
  unfold Anchor.grid
  rw [lintegral_finsetSum _ (fun π _ => hm u.succ π),lintegral_finsetSum _ (fun π _ => hm u.castSucc π)]
  refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
  conv_rhs => rw [← preserve L π]
  refine lintegral_congr fun Y => ?_
  rw [weights]
  have he : slice F u.castSucc π (rotate π Y) = slice F u.succ π Y := by
    unfold slice
    congr 1;funext i
    rw [shift,blockNext,dif_pos (show u.castSucc.val+1 < j+1 from Nat.succ_lt_succ u.isLt)]
    rfl
  rw [he]

lemma uniform (hv : IsRepulsive v) (hL : 0 < L) (T : ℝ)
    {F : Vec Space n → ℝ≥0∞} (hf : Measurable F) (u : Fin (j+1)) :
    sample hv hL T n j (slice F u) = sample hv hL T n j (Quay.lift (fun _ => F)) := by
  induction u using Fin.induction with
  | zero => rfl
  | succ u ih => exact (advance hv.measurable _ _ _ hf u).trans ih

end Bulk.Porch

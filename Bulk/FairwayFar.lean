module

public import Bulk.FairwayBudget

/-! # Testing for an escape during a segment -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fairway
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R A H c δ θ C ε α η K I B D M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}


open Cove (Vec)
open Deck (Follows flag Front Back)
open Sail (path)
open Canal (chain law)
open Breakers (Z)
open BoseGas2D.Gas (pairSum_comp)
open Classical
variable {G : Model (Leg j)} {r₀ : Perm ι} {i₀ w₀ : ι} {F : Paths k j → Space → ℝ≥0∞}
    {e : Deck.Map (Fin n) (k+1) 1} {hn : n = 1*(k+1+1)+p} {σ : Perm (Back 1 p)}
    {Q : Vec Space (1+p)} {P : Vec Space 1} {D₀ : Space → Space → ℝ≥0∞}

variable {W : Paths (k+1) j → Space → ℝ≥0∞} {D : Paths (1+p) j}
open Anchor (apply₂)

open Inward (duration)
open BoseGas2D.Gas.LoopBounds (blocks blockNext)
open Inlet Cut Unfold

def far (L s : ℝ) (X : Paths (k+1) j) (z : Space) := flag (Canal.Escapes L s X z)

lemma far_meas (L s : ℝ) : Measurable (Function.uncurry (far (k:=k) (j:=j) L s)) := by
  have hm (i : Fin (k+1)) (u : Fin (j+1)) :
      Measurable (fun d : Paths (k+1) j × Space => d.1 i u) := by fun_prop
  change Measurable (fun d : Paths (k+1) j × Space => far L s d.1 d.2)
  unfold far flag Canal.Escapes
  refine Measurable.ite ?_ measurable_const measurable_const
  rw [Set.ofPred_or,Set.ofPred_exists]
  refine (MeasurableSet.iUnion fun i => ?_).union ?_
  · rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun u => measurableSet_lt measurable_const
      ((Choice.measurable_torusNorm L).comp ((hm i u).sub (hm 0 0)))
  exact measurableSet_lt measurable_const
    ((Choice.measurable_torusNorm L).comp (measurable_snd.sub (hm 0 0)))

lemma far_le (L s : ℝ) (X : Paths (k+1) j) (z : Space) : far L s X z ≤ 1 := by
  unfold far flag;split <;> simp

lemma far_budget (hL : 0 < L) (hh : 0 < h) (hA : 0 ≤ A) (k j : ℕ) :
    Budget L (kernel (k:=k) (j:=j) L h (far L (A*√((k+1:ℕ)*duration h j))))
       (ENNReal.ofReal (Canal.rate A)) := by
  have ht : 0 < 2*((span k j+1:ℕ)*h) := by positivity
  refine (heat_budget hL ht _).mono fun x y => ?_
  rw [kernel_eq,← Cabin.total (width k j),duration]
  refine le_trans ?_ (Canal.tail hL hh hA x y (span k j))
  refine lintegral_mono fun w => mul_le_mul_right ?_ _
  simp only [far,Canal.out,flag]
  split
  next he => rw [ite_eq_left (Canal.escapes_wide (width k j) he)]
  exact zero_le

end Bulk.Fairway

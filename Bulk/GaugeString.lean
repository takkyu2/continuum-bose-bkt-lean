module

public import Bulk.GaugeSum

/-! # Telescoping along the legs of an admitted string -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gauge
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
open Estuary Yard Basin
open Cove (Vec)
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim)
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_pi_pi)
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}
    {T₀ : G → Paths (k+1) j} {e : Aligned k W G σ π}
open Depot
variable {A₁ : G → Space} {O : Point → Space}
open Dial Side Bulk.Cubic
variable {P₀ : ℝ} {o : Space} {obs : Bulk.Test p}


lemma following (π : Perm (Fin n)) (P : Paths n j) (i : Fin n) (t : Fin (k+1)) :
    P (π (path π i t.val)) 0 =
      after (fun w : Fin (k+1) => P (path π i w.val) 0) (stop π P (k+1) i) t := by
  rw [← Sail.step,after,nextPoint]
  split
  · rfl
  rename_i ht
  rw [show t.val+1 = k+1 by omega];rfl

lemma admitted (hl : 0 < L) (hr : 4*r < L) (z : Space)
    (he : Pass L h r s H b D k W π P G i)
    (hs : s*√(((k+1:ℕ):ℝ)*duration h j) ≤ r) :
    (∑ t : Fin (k+1), segment L z (P (path π i t.val)) (P (π (path π i t.val)) 0)) =
      cost L z (start P i) (stop π P (k+1) i) := by
  let X := fun t : Fin (k+1) => P (path π i t.val) 0
  have h₀ : cost L z (start P i) (X 0) = 0 := by
    have hh : X 0 = start P i := by simp [X,Gate.start]
    rw [hh,Dial.cost,sub_self,direct hl _ 0 (by rw [period_zero,add_zero,norm_zero];linarith)]
    simp [Dial.read,period_zero]
  refine Eq.trans ?_ ((telescope X (stop π P (k+1) i) (cost L z (start P i))).trans (by rw [h₀,sub_zero]))
  refine sum_congr rfl fun t _ => ?_
  rw [following π P i t]
  refine near hl hr z _ _ (he.inside t) ?_
  unfold after nextPoint
  split
  · exact he.inside _ 0
  exact he.near.trans hs

end Bulk.Gauge

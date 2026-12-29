module

public import Bulk.DepotView
public import Bulk.DepotPotential

/-! # The exterior kinetic factor is invariant across the fiber -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Depot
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


lemma next (π : Perm (Fin n)) (P : Paths n j) (i : Fin n) (t : Fin (k+1)) :
    P (π (path π i t.val)) 0 =
      blockNext (strip π k P i) (fun _ _ => stop π P (k+1) i) t 0 := by
  rw [← Sail.step,blockNext]
  split
  · rfl
  rename_i he
  rw [show t.val+1=k+1 by omega];rfl

def sink (σ : Perm (Fin n)) (k : ℕ) (G : Finset (Fin n)) (Y : Fin n → Space)
    (u : Rear σ k G) := Y (σ (label σ k G u))

lemma kinetic (ha : a+1 = (k+1)*(j+1)) (e : Aligned k W G σ π)
    (Z : Paths (spare σ k G).card j) (X : G → Space) (M : G → Vec Space a) (L h : ℝ) :
    let R := head σ k G Z X
    let Y := last G (endAt σ k R) π
    links (blockKernel (hop L h)) π (fill ha e Z X M) =
      (∏ i, LoopBounds.arc L h h (Y i) (Fin.cons (X i) (M i))) *
      Harbor.product L h Z (sink σ k G R) := by
  intro R Y
  let P := fill ha e Z X M
  rw [links,← Equiv.prod_comp (line e),Fintype.prod_sum_type,Fintype.prod_prod_type]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun u _ => ?_)
  · have hh : strip π k P i = blocks ha (Fin.cons (X i) (M i)) :=
      read_strip e Z (group ha X M) i
    have hy : stop π P (k+1) i = Y i := (view ha e Z X M).dest _ i.property
    rw [← arc_blocks ha,← hh,← hy,chain,blockKernel]
    refine prod_congr rfl fun t _ => ?_
    change blockKernel (hop L h) (strip π k P i t) (P (π (path π i t.val))) =
      blockKernel (hop L h) (strip π k P i t)
        (blockNext (strip π k P i) (fun _ _ => stop π P (k+1) i) t)
    rw [blockKernel_eq_arc,blockKernel_eq_arc,next π P i t]
  have h₀ : label σ k G u ∈ spare σ k G := (Fen.index (spare σ k G) u).property
  have hi : label σ k G u ∉ G := fun h => not_spare h h₀
  change blockKernel (hop L h) (P (label σ k G u)) (P (π (label σ k G u))) =
    LoopBounds.arc L h h (sink σ k G R u) (Z u)
  rw [blockKernel_eq_arc,← e.agree _ hi]
  unfold P fill
  rw [read_rear]
  exact congrArg (fun y => LoopBounds.arc L h h y (Z u)) (fixed ha e Z X M (before h₀))

end Bulk.Depot

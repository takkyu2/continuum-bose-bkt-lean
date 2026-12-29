module

public import Bulk.PortalMeas
public import Bulk.DepotFull

/-! # A single open kinetic link through the disjoint string coordinates -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Portal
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


def targets (π : Perm (Fin n)) (P : Paths n j) (l : Fin n) (z : Space) :=
  Function.update (fun i => P (π i) 0) l z

def gap (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (π : Perm (Fin n))
    (P : Paths n j) (w : Fin n) (z : Space) :=
  Harbor.gas v L h l P (targets π P w z)

lemma next (e : Aligned k W G σ π) (i w : G) (t : Fin (k+1))
    (hw : stop π P (k+1) w = Y (π w)) (z : Space) :
    targets π P (path π i k) z (path π w t.val) =
      blockNext (strip π k P w) (fun _ _ => Function.update Y (π i) z (π w)) t 0 := by
  by_cases he : t.val+1 < k+1
  · have hn : path π w t.val ≠ path π i k := by
      intro h
      have ht : (w,t) = (i,Fin.last k) :=
        Sum.inl.inj ((line e).injective (show line e (.inl (w,t)) =
          line e (.inl (i,Fin.last k)) from h))
      have hh := congrArg (fun p => p.2.val) ht
      simp at hh
      omega
    rw [targets,Function.update_of_ne hn,← Sail.step,blockNext,dite_eq_left he]
    rfl
  have ht : t.val = k := by omega
  rw [targets,ht,blockNext,dite_eq_right he]
  by_cases hi : w = i
  · subst w
    rw [Function.update_self,Function.update_self]
  have hi' : (w:Fin n) ≠ i := fun h => hi (Subtype.ext h)
  have hn : path π w k ≠ path π i k := fun h => hi' (((π ^ k : Perm (Fin n))).injective h)
  rw [Function.update_of_ne hn,Function.update_of_ne (show π w ≠ π i from
    fun h => hi' (π.injective h)),← Sail.step]
  exact hw

lemma split (ha : a+1 = (k+1)*(j+1)) (e : Aligned k W G σ π)
    (Z : Paths (spare σ k G).card j) (X : G → Space) (M : G → Vec Space a)
    (L h : ℝ) (i : G) (z : Space) :
    let R := Depot.head σ k G Z X
    let Y := Lane.last G (Function.update (endAt σ k R) (π i) z) π
    let P := fill ha e Z X M
    Harbor.product L h P (targets π P (path π i k) z) =
      (∏ w, LoopBounds.arc L h h (Y w) (Fin.cons (X w) (M w))) *
      Harbor.product L h Z (sink σ k G R) := by
  intro R Y P
  rw [Harbor.product,← Equiv.prod_comp (line e),Fintype.prod_sum_type,Fintype.prod_prod_type]
  refine congrArg₂ (· * ·) (prod_congr rfl fun w _ => ?_) (prod_congr rfl fun u _ => ?_)
  · have hh : strip π k P w = blocks ha (Fin.cons (X w) (M w)) :=
      read_strip e Z (group ha X M) w
    rw [← arc_blocks ha,← hh,chain]
    refine prod_congr rfl fun t _ => ?_
    rw [blockKernel_eq_arc]
    exact congrArg (fun y => LoopBounds.arc L h h y (strip π k P w t))
      (next e i w t ((view ha e Z X M).dest _ w.property) z)
  have h₀ : label σ k G u ∈ spare σ k G := (Fen.index (spare σ k G) u).property
  have hi : label σ k G u ∉ G := fun h => not_spare h h₀
  have hn : label σ k G u ≠ path π i k := (Depot.sep e (i,Fin.last k) u).symm
  change LoopBounds.arc L h h (targets π P (path π i k) z (label σ k G u))
    (P (label σ k G u)) = LoopBounds.arc L h h (sink σ k G R u) (Z u)
  rw [targets,Function.update_of_ne hn,← e.agree _ hi]
  unfold P fill
  rw [read_rear]
  exact congrArg (fun y => LoopBounds.arc L h h y (Z u)) (fixed ha e Z X M (before h₀))

end Bulk.Portal

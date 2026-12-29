module

public import Bulk.DepotKinetic

/-! # Reconstructing the full joint density on an allowed interior -/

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


def outer (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (σ : Perm (Fin n)) (k : ℕ)
    (G : Finset (Fin n)) (Z : Paths (spare σ k G).card j) (X : G → Space) :=
  Harbor.gas v L h l Z (sink σ k G (head σ k G Z X))

lemma full (ha : a+1 = (k+1)*(j+1)) (e : Aligned k W G σ π)
    (Z : Paths (spare σ k G).card j) (X : G → Space) (M : G → Vec Space a)
    (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ)
    (hi : ∀ i, Inside L r (X i) (group ha X M i)) :
    let R := head σ k G Z X
    let Y := last G (endAt σ k R) π
    Harbor.full v L h l π (fill ha e Z X M) =
      outer v L h l σ k G Z X * weight ha v L h r l Z X Y M := by
  intro R Y
  have hh (i : G) : price ha L h r (X i) (Y i) (M i) =
      LoopBounds.arc L h h (Y i) (Fin.cons (X i) (M i)) := ite_eq_left (hi i)
  have he := kinetic ha e Z X M L h
  change links (blockKernel (hop L h)) π (fill ha e Z X M) *
    fac (-pairSum (legEnergy v L h l) (lay e Z (group ha X M))) = _
  rw [he,potential,outer,Harbor.gas,weight]
  simp_rw [hh]
  unfold Y R
  ac_rfl

end Bulk.Depot

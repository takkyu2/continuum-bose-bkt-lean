module

public import Bulk.PortalSplit
public import Bulk.AnchorGrid

/-! # The open path density and its factorization with the old exterior -/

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


lemma gap_meas {Ω : Type} [MeasurableSpace Ω] (hv : Measurable v)
    (L h : ℝ) (l : ℕ) (π : Perm (Fin n)) (i : Fin n)
    {F : Ω → Paths n j} {u₀ : Ω → Space} (hf : Measurable F) (hu : Measurable u₀) :
    Measurable (fun w => gap v L h l π (F w) i (u₀ w)) := by
  refine Anchor.gas_comp hv L h l hf (show Measurable (fun w => targets π (F w) i (u₀ w)) from ?_)
  refine measurable_pi_iff.mpr fun t => ?_
  by_cases he : t = i
  · simp only [targets,he,Function.update_self];exact hu
  simp only [targets,Function.update_of_ne he]
  fun_prop

lemma full (ha : a+1 = (k+1)*(j+1)) (e : Aligned k W G σ π)
    (Z : Paths (spare σ k G).card j) (X : G → Space) (M : G → Vec Space a)
    (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (i : G) (z : Space)
    (hi : ∀ i, Inside L r (X i) (group ha X M i)) :
    let R := Depot.head σ k G Z X
    let Y := Lane.last G (Function.update (endAt σ k R) (π i) z) π
    gap v L h l π (fill ha e Z X M) (path π i k) z =
      outer v L h l σ k G Z X * Depot.weight ha v L h r l Z X Y M := by
  intro R Y
  have hh (i : G) : price ha L h r (X i) (Y i) (M i) =
      LoopBounds.arc L h h (Y i) (Fin.cons (X i) (M i)) := ite_eq_left (hi i)
  have he := Portal.split ha e Z X M L h i z
  change Harbor.product L h (fill ha e Z X M)
    (targets π (fill ha e Z X M) (path π i k) z) *
    fac (-pairSum (legEnergy v L h l) (lay e Z (group ha X M))) = _
  rw [he,Depot.potential,outer,Harbor.gas,Depot.weight]
  simp_rw [hh]
  unfold Y R
  ac_rfl

end Bulk.Portal

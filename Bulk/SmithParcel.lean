module

public import Bulk.SmithJoint

/-! # Disintegration according to the two largest sets -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Smith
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
open Hearth Gauge
variable {V₁ V₂ : Finset Space} {ξ : ℝ}


def sliceMass (v : Space → ℝ≥0∞) (L h r s H b D ε : ℝ) (l k : ℕ)
    (W I G : Finset (Fin n)) (π : Perm (Fin n)) (P : Paths n j) :=
  if Both L h r s H b D ε k W I π P G then Harbor.full v L h l π P else 0

lemma sliceMass_meas (hv : Measurable v) (L h r s H b D ε : ℝ) (l k : ℕ)
    (W I G : Finset (Fin n)) (π : Perm (Fin n)) :
    Measurable (sliceMass (j:=j) v L h r s H b D ε l k W I G π) :=
  Measurable.ite (both_meas ..) (Harbor.full_meas hv L h l j π) measurable_const

def Witness (L h r s H b D ε : ℝ) (k : ℕ) (W I G : Finset (Fin n)) (σ : Perm (Fin n))
    (Z : Paths (spare σ k G).card j) (X : G → Space) (τ : Perm (Fin n)) (Q : Paths n j) :=
  let R := Depot.head σ k G Z X
  View k W G σ R (endAt σ k R) Z τ Q ∧ Both L h r s H b D ε k W I τ Q G

lemma criterion (ha : a+1 = (k+1)*(j+1)) (e : Aligned k W G σ π)
    (hh : 0 < h) (hr : Witness L h r s H b D ε k W I G σ Z A₁ τ Q) (M : G → Vec Space a) :
    let R := Depot.head σ k G Z A₁
    Both L h r s H b D ε k W I π (fill ha e Z A₁ M) G ↔
      Legal L h r s H k Z G R (endAt σ k R) σ π ∧
      (∀ i, Inside L r (A₁ i) (group ha A₁ M i)) ∧
      screen L h r ε (origins I Q) (terminals k I τ Q) A₁ (last G (endAt σ k R) π) (group ha A₁ M) := by
  intro R
  refine (Hearth.criterion hr.1 (view ha e Z A₁ M) hh hr.2).trans (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨hi,he⟩
    refine ⟨fun i => ?_,fun i => ?_⟩
    · simpa only [Depot.head,dite_eq_left i.property,fill,read_strip] using hi i
    have h₁ := he i
    rw [show Depot.head σ k G Z A₁ i = A₁ i by rw [Depot.head,dite_eq_left i.property],
      fill,read_strip] at h₁
    exact h₁
  rintro ⟨hi,he⟩
  refine ⟨fun i => ?_,fun i => ?_⟩
  · rw [Depot.head,dite_eq_left i.property,fill,read_strip]
    exact hi _
  rw [show Depot.head σ k G Z A₁ i = A₁ i by rw [Depot.head,dite_eq_left i.property],
    fill,read_strip]
  exact he i

end Bulk.Smith

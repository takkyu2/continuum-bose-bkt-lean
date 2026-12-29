module

public import Bulk.DepotFull

/-! # Physical densities on a slice of a single permutation fiber -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Side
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


def parcel (v : Space → ℝ≥0∞) (L h r s H b D : ℝ) (l k : ℕ)
    (W G : Finset (Fin n)) (π : Perm (Fin n)) (P : Paths n j) :=
  if Peak L h r s H b D k W π P G then Harbor.full v L h l π P else 0

def Ready (L h r s H b D : ℝ) (k : ℕ) (W G : Finset (Fin n)) (σ : Perm (Fin n))
    (Z : Paths (spare σ k G).card j) (X : G → Space) :=
  let R := Depot.head σ k G Z X
  ∃ π P, View k W G σ R (endAt σ k R) Z π P ∧ Peak L h r s H b D k W π P G

lemma parcel_meas (hv : Measurable v) (L h r s H b D : ℝ) (l k : ℕ)
    (W G : Finset (Fin n)) (π : Perm (Fin n)) :
    Measurable (parcel (j:=j) v L h r s H b D l k W G π) :=
  Measurable.ite (peak_meas ..) (Harbor.full_meas hv L h l j π) measurable_const

lemma criterion (ha : a+1 = (k+1)*(j+1)) (e : Aligned k W G σ π)
    (hh : 0 < h) (hr : Ready L h r s H b D k W G σ Z A₁) (M : G → Vec Space a) :
    let R := Depot.head σ k G Z A₁
    Peak L h r s H b D k W π (fill ha e Z A₁ M) G ↔
      Legal L h r s H k Z G R (endAt σ k R) σ π ∧
        ∀ i, Inside L r (A₁ i) (group ha A₁ M i) := by
  obtain ⟨τ,P,ht,hp⟩ := hr
  refine (ht.criterion (view ha e Z A₁ M) hh hp).trans (and_congr_right fun _ => ?_)
  refine forall_congr' fun i => ?_
  rw [Depot.head,dite_eq_left i.property,fill,read_strip]

end Bulk.Side

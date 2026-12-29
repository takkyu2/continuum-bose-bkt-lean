module

public import Bulk.SmithGrid

/-! # Reintegrating an arbitrary admissible subset leaves the larger set unchanged -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rejection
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

lemma admit_fill (ha : a+1 = (k+1)*(j+1)) (e : Aligned k W G σ π)
    (Z : Paths (spare σ k G).card j) (A₁ : G → Space) (N : G → Vec Space a)
    (hp : View k W G σ (Depot.head σ k G Z A₁) (endAt σ k (Depot.head σ k G Z A₁)) Z π P)
    (hg : Admit L h r s H b D k W π P G)
    (hi : ∀ i, Inside L r (A₁ i) (group ha A₁ N i)) :
    Admit L h r s H b D k W π (fill ha e Z A₁ N) G := by
  have hw := view ha e Z A₁ N
  have hu := hp.echo hw
  intro i hm
  have hc := (hp.legal hg).2 ⟨i,hm⟩
  refine ⟨hu.light (hg i hm).light (hg _ (hu.fixes.take hm)).light,?_,?_,?_,?_⟩
  · rw [hw.origin _ hm,Depot.head,dite_eq_left hm,fill]
    change Inside L r (A₁ ⟨i,hm⟩) (strip π k (lay e Z (group ha A₁ N)) (⟨i,hm⟩ : G).val)
    rw [read_strip]
    exact hi ⟨i,hm⟩
  · rw [hw.origin _ hm,hw.dest _ hm]
    exact hc.near
  · rw [hw.cost,hw.origin _ hm]
    exact hc.start
  rw [hw.cost,hw.dest _ hm]
  exact hc.stop

lemma confined (ha : a+1 = (k+1)*(j+1)) (e : Aligned k W G σ π)
    (Z : Paths (spare σ k G).card j) (A₁ : G → Space) (N : G → Vec Space a)
    (hg : Admit L h r s H b D k W π (fill ha e Z A₁ N) G) :
    ∀ i, Inside L r (A₁ i) (group ha A₁ N i) := by
  intro i
  have hu := (hg _ i.property).inside
  rw [(view ha e Z A₁ N).origin _ i.property,Depot.head,dite_eq_left i.property,fill,read_strip] at hu
  exact hu

end Bulk.Rejection

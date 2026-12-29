module

public import Bulk.AnvilTotal

/-! # The screened entries use the original phase readings -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Anvil
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Basin
variable {z₁ z₂ : Point} {X : ℝ}
open Avenue
variable {θ ζ y₀ J W₀ : ℝ}
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}
open Dial
variable {U₁ U₂ : Fin n → Space} {S : Finset G} {ξ : ℝ} {V₁ V₂ : Finset Space}
    {F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q}


def observe (hG : Grid g L B P) (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q) (l : ℕ)
    (E : Paths m j) (V₁ V₂ : Finset Space) (S : Finset G)
    (X Y : Fin n → Space) (σ : Perm (Fin n)) (z : Space) :
    Rail.Reading (form F B P g l E V₁ V₂ G S X Y σ) z where
  cost := (hG.observe F.toFit q l E S X Y σ z).cost
  entry := (hG.observe F.toFit q l E S X Y σ z).entry
  exit := (hG.observe F.toFit q l E S X Y σ z).exit
  split := (hG.observe F.toFit q l E S X Y σ z).split

end Bulk.Anvil

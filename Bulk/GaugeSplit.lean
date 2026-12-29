module

public import Bulk.GaugeString

/-! # An invariant exterior phase on each slice of the path integral -/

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


def exterior (L : ℝ) (z : Space) (σ : Perm (Fin n)) (k : ℕ) (G : Finset (Fin n))
    (Z : Paths (spare σ k G).card j) (X : G → Space) :=
  ∑ u, segment L z (Z u) (sink σ k G (Depot.head σ k G Z X) u)

lemma split (ha : a+1 = (k+1)*(j+1)) (e : Aligned k W G σ π)
    (Z : Paths (spare σ k G).card j) (X : G → Space) (M : G → Vec Space a)
    (hl : 0 < L) (hr : 4*r < L) (z : Space)
    (hp : Peak L h r s H b D k W π (fill ha e Z X M) G)
    (hs : s*√(((k+1:ℕ):ℝ)*duration h j) ≤ r) :
    let Y := Depot.head σ k G Z X
    phase L z π (fill ha e Z X M) =
      exterior L z σ k G Z X + selected L z G Y (endAt σ k Y) π := by
  intro Y
  let Q := fill ha e Z X M
  rw [phase,← Equiv.sum_comp (line e),Fintype.sum_sum_type,Fintype.sum_prod_type,
    add_comm (exterior ..),selected,exterior]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun u _ => ?_)
  · refine sum_bij (fun i _ => i.val) (fun i _ => i.property)
      (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ⟨⟨w,hw⟩,mem_univ _,rfl⟩) ?_
    intro i _
    refine (admitted hl hr z (hp.1 _ i.property) hs).trans ?_
    rw [(view ha e Z X M).origin _ i.property,(view ha e Z X M).dest _ i.property]
  have h₀ : label σ k G u ∈ spare σ k G := (Fen.index (spare σ k G) u).property
  have hi : label σ k G u ∉ G := fun h => not_spare h h₀
  change segment L z (Q (label σ k G u)) (Q (π (label σ k G u)) 0) =
    segment L z (Z u) (sink σ k G Y u)
  rw [← e.agree _ hi]
  unfold Q fill
  rw [read_rear]
  exact congrArg (segment L z (Z u)) (fixed ha e Z X M (before h₀))

end Bulk.Gauge

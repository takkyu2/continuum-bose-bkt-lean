module

public import Bulk.AnvilBill
public import Bulk.AnvilObserve

/-! # Transport with an arbitrary number of rows per site -/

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


structure Terms (p c : ℕ) (s C A H q η δ : ℝ) : Prop where
  count : 0 < c
  lo : 0 ≤ η
  hi : η ≤ 1
  nn : 0 ≤ δ
  tail : Tail p c (share s C A H/4) δ
  mix : 2*ENNReal.ofReal (3*q) + ENNReal.ofReal δ ≤ ENNReal.ofReal (η^4)

lemma matching (hG : Grid g L B P) (ht : 45*B ≤ s*√(duration h a))
    (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q) (l : ℕ)
    (he : Valid L h r s H b D k E V₁ V₂ G U₁ U₂ σ)
    (htm : Terms p c s C A H q η δ) (obs : Bulk.Test p)
    (hj : ∀ x y : Vertex g, obs.jump x y = 0) (t : ℝ) :
    let u := mass ha v L h r s H ε l E V₁ V₂ G U₁ U₂ σ
    (∑ π, debit g obs η (Lane.short (2*c) (pool L B (Avenue.center P) G U₁ U₂ π)) * u π) ≤
      ∑ π, ENNReal.ofReal (obs.pay (t+selected L obs.z G U₁ U₂ π)) * u π := by
  intro u
  refine Meter.compare (fun S : Finset G => bounded hG ht F l E V₁ V₂ S U₁ U₂ σ) ?_ (finite F l he)
    htm.lo htm.hi htm.nn htm.tail htm.mix
    (fun S π w => Drop c (pool L B (Avenue.center P) G U₁ U₂ π) S (Rail.index w))
    (fun π => erase g (Lane.short (2*c) (pool L B (Avenue.center P) G U₁ U₂ π)))
    ?_ (bill hG F l htm.count he) obs (fun S => observe hG F l E V₁ V₂ S U₁ U₂ σ obs.z)
    hj (selected L obs.z G U₁ U₂) ?_ t
  · intro π
    simp only [total F B P g l he]
    exact (book F l he π).1
  · intro S π hw w hs
    rw [total F B P g l he,part] at hw
    exact hG.supply F.toFit q l (Classical.byContradiction fun hv => hw (ite_eq_right hv)) w hs
  intro S π
  simp only [Rail.reading,observe,Grid.observe,sum_ite_mem,univ_inter,selected]

end Bulk.Anvil

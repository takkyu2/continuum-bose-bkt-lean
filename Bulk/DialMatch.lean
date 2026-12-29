module

public import Bulk.DialBill

/-! # Current comparison after integrating the insides of the selected paths -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dial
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
variable {U₁ U₂ : Fin n → Space} {S : Finset G} {F : Fit ha v C R L h r s A H}


def debit (g : ℕ) [NeZero g] (obs : Bulk.Test p) (η : ℝ) (J : Point → Prop) :=
  ENNReal.ofReal (worstMean η (erase g J) obs.budget)

def selected (L : ℝ) (z : Space) (G : Finset (Fin n)) (X Y : Fin n → Space) (π : Perm (Fin n)) :=
  ∑ i ∈ G, cost L z (X i) (Y (π i))

structure Terms (p c : ℕ) (s C A H q η ε : ℝ) : Prop where
  lo : 0 ≤ η
  hi : η ≤ 1
  nn : 0 ≤ ε
  tail : Tail p c (share s C A H/2) ε
  mix : fine c q + ENNReal.ofReal ε ≤ ENNReal.ofReal (η^4)

lemma Grid.matching (hG : Grid g L B P) (ht : 45*B ≤ s*√(duration h a))
    (F : Loose ha v C R L h r s A H b q D) (l : ℕ)
    (he : Lane.Valid L h r s H b D k E G U₁ U₂ σ)
    (htm : Terms p c s C A H q η ε) (obs : Bulk.Test p)
    (hj : ∀ x y : Vertex g, obs.jump x y = 0) (t : ℝ) :
    let u := Lane.mass ha v L h r s H l E G U₁ U₂ σ
    (∑ π, debit g obs η (Lane.short c (pool L B (Avenue.center P) G U₁ U₂ π)) * u π) ≤
      ∑ π, ENNReal.ofReal (obs.pay (t+selected L obs.z G U₁ U₂ π)) * u π := by
  intro u
  refine Meter.compare (fun S : Finset G => hG.entry ht F.toFit q l E S U₁ U₂ σ) ?_ (finite F l he)
    htm.lo htm.hi htm.nn htm.tail htm.mix
    (fun S π w => Drop c (pool L B (Avenue.center P) G U₁ U₂ π) S (Rail.index w))
    (fun π => erase g (Lane.short c (pool L B (Avenue.center P) G U₁ U₂ π)))
    ?_ (hG.bill F l c he) obs (fun S => hG.observe F.toFit q l E S U₁ U₂ σ obs.z)
    hj (selected L obs.z G U₁ U₂) ?_ t
  · intro π
    simp only [total]
    exact (book F l he π).1
  · intro S π hw w hs
    rw [total,piece] at hw
    exact hG.supply F.toFit q l (Classical.byContradiction fun hv => hw (ite_eq_right hv)) w hs
  intro S π
  simp only [Rail.reading,Grid.observe,sum_ite_mem,univ_inter,selected]

end Bulk.Dial

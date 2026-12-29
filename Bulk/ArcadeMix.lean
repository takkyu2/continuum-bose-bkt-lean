module

public import Bulk.ArcadePlug

/-! # Two oriented comparisons in an exterior configuration -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Arcade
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
open Dial
variable {D₁ κ₀ : ℝ}


def debit (p : ℕ) (η κ₀ : ℝ) (u₁ u₂ : Vertex g) (J : Point → Prop) :=
  ENNReal.ofReal (worstMean η (erase g J) (Spur.gain p κ₀ u₁ u₂))

def due (F : Fit ha v C R L h r s A H) (q B P : ℝ) (l : ℕ) (E : Paths m j)
    (G : Finset (Fin n)) (X Y : Fin n → Space) (σ : Perm (Fin n)) (u₁ u₂ : Vertex g) :=
  ∑ S : Finset G, Spur.bill (board F q B P g l E G S X Y σ) (share s C A H/2) u₁ u₂

lemma cuts (hG : Grid g L B P) (ht : 45*B ≤ s*√(duration h a))
    (F : Loose ha v C R L h r s A H b q D) (l : ℕ)
    (he : Lane.Valid L h r s H b D k E G U₁ U₂ σ)
    (htm : Terms p c s C A H q η ε) (hne : u₁ ≠ u₂) (hκ : 0 < κ₀) :
    let u := Lane.mass ha v L h r s H l E G U₁ U₂ σ
    (∑ π, debit p η κ₀ u₁ u₂ (Lane.short c (pool L B (Avenue.center P) G U₁ U₂ π)) * u π) ≤
      due F.toFit q B P l E G U₁ U₂ σ u₁ u₂ + due F.toFit q B P l E G U₁ U₂ σ u₂ u₁ := by
  intro u
  refine Meter.cuts (fun S : Finset G => hG.entry ht F.toFit q l E S U₁ U₂ σ) ?_ (finite F l he)
    htm.lo htm.hi htm.nn htm.tail htm.mix
    (fun S π w => Drop c (pool L B (Avenue.center P) G U₁ U₂ π) S (Rail.index w))
    (fun π => erase g (Lane.short c (pool L B (Avenue.center P) G U₁ U₂ π)))
    ?_ (hG.bill F l c he) hne hκ
  · intro π
    simp only [Dial.total]
    exact (book F l he π).1
  intro S π hw w hs
  rw [Dial.total,piece] at hw
  exact hG.supply F.toFit q l (Classical.byContradiction fun hv => hw (ite_eq_right hv)) w hs

lemma upper (hG : Grid g L B P) (ht : 45*B ≤ s*√(duration h a))
    (F : Loose ha v C R L h r s A H b q D) (l : ℕ)
    (he : Lane.Valid L h r s H b D k E G U₁ U₂ σ) :
    due F.toFit q B P l E G U₁ U₂ σ u₁ u₂ ≤
      ∑ π, Lane.mass ha v L h r s H l E G U₁ U₂ σ π := by
  refine le_trans (sum_le_sum (s:=univ) fun S : Finset G => fun _ =>
    Spur.upper (x:=u₁) (y:=u₂) (hG.entry ht F.toFit q l E S U₁ U₂ σ)) ?_
  rw [sum_comm]
  simp only [Dial.total]
  exact le_of_eq (sum_congr rfl fun π _ => (book F l he π).1)

end Bulk.Arcade

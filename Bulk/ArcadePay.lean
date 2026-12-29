module

public import Bulk.ArcadeMix

/-! # Paying for a fixed replacement by the mass with one changed column -/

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


def cutMass (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r s H B P : ℝ) (l : ℕ)
    (E : Paths m j) (G : Finset (Fin n)) (X Y : Fin n → Space)
    (σ : Perm (Fin n)) (u₁ : Vertex g) (z : Space) :=
  ∑ π : Perm (Fin n), ∑ i ∈ G, if torusNorm L (Y (π i) - Dial.site P u₁) < 23*B then
    Lane.mass ha v L h r s H l E G X (Function.update Y (π i) z) σ π else 0

lemma pay (hG : Grid g L B P) (ht : 45*B ≤ s*√(duration h a))
    (F : Loose ha v C R L h r s A H b q D) (l : ℕ)
    (he : ∀ e, Lane.Valid L h r s H b D k E G U₁ (Function.update U₂ e z) σ)
    (hy : torusNorm L (z - Dial.site P u₂) < B) (hz : hazard L h r (k+1) z E ≤ H) :
    due F.toFit q B P l E G U₁ U₂ σ u₁ u₂ ≤
      cutMass ha v L h r s H B P l E G U₁ U₂ σ u₁ z := by
  unfold due cutMass
  refine le_trans (sum_le_sum fun S _ =>
    (plug hG ht F.toFit q l S U₁ U₂ σ hy hz).pay
      (hG.entry ht F.toFit q l E S U₁ U₂ σ) u₁) ?_
  rw [sum_comm]
  refine sum_le_sum fun π _ => ?_
  rw [sum_comm,← sum_subset (subset_univ G)]
  swap
  ·
    intro i _ hh
    refine sum_eq_zero fun S _ => ite_eq_right ?_
    rintro ⟨⟨⟨u,rfl,_⟩,_⟩,_⟩
    exact hh u.property
  refine sum_le_sum fun i _ => ?_
  split
  · rw [← (book F l (he (π i)) π).1]
    refine sum_le_sum fun S _ => ?_
    split
    · exact (Dial.total ..).le
    exact zero_le
  next hn =>
    exact le_of_eq (sum_eq_zero fun S _ => ite_eq_right fun h => hn h.2.2)

end Bulk.Arcade

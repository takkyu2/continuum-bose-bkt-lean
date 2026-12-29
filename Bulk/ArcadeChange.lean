module

public import Bulk.ArcadeRoom
public import Bulk.ArcadePay

/-! # Uniformly admissible tables after a separated replacement -/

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


lemma Room.change (hh : Room L r b D G U₁ U₂ σ) (hD : 0 ≤ D)
    (hr : 0 < r) (hl : r ≤ L) (hz : Clear L b z U₂) (e : Fin n) :
    Room L r b (limit D) G U₁ (Function.update U₂ e z) σ := by
  refine ⟨hh.start,?_,?_⟩
  · intro π hπ i hi w hw hne
    simp only [Function.comp_apply]
    by_cases hu : π i = e
    · have hw' : π w ≠ e := fun he => hne (π.injective (hu.trans he.symm))
      rw [hu,Function.update_self,Function.update_of_ne hw',Choice.torusNorm_sub_comm]
      exact hz _
    rw [Function.update_of_ne hu]
    by_cases hw' : π w = e
    · rw [hw',Function.update_self]
      exact hz _
    rw [Function.update_of_ne hw']
    exact hh.stop _ hπ _ hi _ hw hne
  intro π hπ i hi
  let t := Function.update U₂ e z (π i)
  let J := G.filter fun w => torusNorm L (U₂ (π w)-t) ≤ 5*r
  have he := (hh.count _ hπ).ball hr hl hD t
  change (J.card:ℝ) + 1 ≤ limit D at he
  refine le_trans (Nat.cast_le.mpr (card_le_card (t:=insert (π.symm e) J) ?_)) ?_
  · intro w hw
    obtain ⟨hw,h₁⟩ := mem_filter.mp hw
    by_cases hw' : π w = e
    · exact mem_insert.mpr (Or.inl (π.eq_symm_apply.mpr hw'))
    simp only [Function.comp_apply,Function.update_of_ne hw'] at h₁
    exact mem_insert_of_mem (mem_filter.mpr ⟨hw,h₁⟩)
  refine le_trans ?_ he
  exact_mod_cast card_insert_le (π.symm e) J

lemma Room.pay (hh : Room L r b D G U₁ U₂ σ) (hD : 0 ≤ D)
    (hG : Grid g L B P) (ht : 45*B ≤ s*√(duration h a))
    (F : Loose ha v C R L h r s A H b q (limit D)) (l : ℕ)
    (hr : 0 < r) (hl : r ≤ L) (hc : Clear L b z U₂)
    (hy : torusNorm L (z - Dial.site P u₂) < B) (hz : hazard L h r (k+1) z E ≤ H) :
    due F.toFit q B P l E G U₁ U₂ σ u₁ u₂ ≤
      cutMass ha v L h r s H B P l E G U₁ U₂ σ u₁ z :=
  Arcade.pay hG ht F l (fun e => (hh.change hD hr hl hc e).valid le_rfl) hy hz

end Bulk.Arcade

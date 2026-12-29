module

public import Bulk.AnvilTotal
public import Bulk.AnvilCharge

/-! # Charges for the loss of well supplied vertices -/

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


lemma bill (hG : Grid g L B P) (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q) (l : ℕ)
    (hc : 0 < c) (he : Valid L h r s H b D k E V₁ V₂ G U₁ U₂ σ) (π : Perm (Fin n))
    (I : Finset (Vertex g))
    (hi : ∀ w ∈ I, w ∉ erase g (Lane.short (2*c) (pool L B (Avenue.center P) G U₁ U₂ π))) :
    (∑ S : Finset G, if ∀ w ∈ I, Drop c (pool L B (Avenue.center P) G U₁ U₂ π) S (Rail.index w)
      then Rail.total (form F B P g l E V₁ V₂ G S U₁ U₂ σ) π else 0) ≤
        (2*ENNReal.ofReal (3*q))^I.card * mass ha v L h r s H ε l E V₁ V₂ G U₁ U₂ σ π := by
  let R₀ := pool L B (Avenue.center P) G U₁ U₂ π
  have hr : ∀ z ∈ I.image Rail.index, 2*c ≤ (R₀ z).card := by
    rw [forall_mem_image]
    exact fun w hw => not_lt.mp fun hn => hi w hw (mem_filter.mpr ⟨mem_univ _,hn⟩)
  have hh := charge (I₀:=∅) (Z₀:=I.image Rail.index) (R₀:=R₀) hc (book F l he π).2
    (fun _ hz _ ht => pools (hG.sites le_rfl) G U₁ U₂ π (Dial.subset I hz) (Dial.subset I ht)) (by simp) hr
  simp only [claim,empty_subset,true_and,card_empty,pow_zero,one_mul,
    forall_mem_image,card_image_of_injective _ Rail.index_inj] at hh
  simp only [total F B P g l he]
  exact hh

end Bulk.Anvil

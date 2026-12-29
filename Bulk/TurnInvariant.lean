module

public import Bulk.TurnOutside

/-! # The spectator weight is constant on the permissible rematchings -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j : ℕ} {X : Par} {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j} {q H : ℝ}


variable {e π τ : Perm (Fin n)}

lemma Good.weight_comp (h : Good X H j) (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U)
    (he : still e (G \ (S₁ ∪ S₂))) :
    weight X U σ G S₁ S₂ A (B ∘ e) y ω = weight X U σ G S₁ S₂ A B y ω := by
  have he' := he.restrict (Finset.sdiff_subset : G \ (S₁ ∪ S₂) ⊆ G)
  have h1 (i) (hi : i ∈ S₁ ∪ S₂) : (B ∘ e) i = B i := by
    rw [Function.comp_apply,he i (fun ht => (Finset.mem_sdiff.mp ht).2 hi)]
  have h2 (i) (hi : i ∉ G) : (B ∘ e) i = B i := by rw [Function.comp_apply,he' i hi]
  have h3 : (∀ i ∈ S₁ ∪ S₂, Tested X G A (B ∘ e) y ω i (y i)) ↔
      ∀ i ∈ S₁ ∪ S₂, Tested X G A B y ω i (y i) := by
    refine forall₂_congr fun i hi => ?_
    rw [h.tested,h.tested,h1 i hi]
  have h4 : base X σ G A (B ∘ e) y ω = base X σ G A B y ω := by
    unfold base
    rw [outWeight_congr (v := X.v) (L := X.L) (h := X.h) (m := X.m)
      (w := sndArm y ω) (fun _ _ => rfl) h2]
  have h5 : ∀ i ∈ S₁ ∪ S₂, armPair X G A (B ∘ e) y ω i (y i) =
      armPair X G A B y ω i (y i) := by
    intro i hi
    rw [armPair,armPair,h1 _ hi]
  have h6 := hU.dep S₂ (sndArm y ω) (sndArm y ω) y y (B ∘ e) B (fun _ _ => rfl)
    (fun i hi => ⟨rfl,h1 i (Finset.mem_union_right _ hi)⟩)
  unfold weight
  simp only [h.outside he',h3,h4,Finset.prod_congr rfl h5,h6]

lemma Good.back (h : Good X H j) (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U)
    (he : ∀ i ∉ G \ (S₁ ∪ S₂), π i = τ i) :
    weight X U σ G S₁ S₂ A (B ∘ π) y ω = weight X U σ G S₁ S₂ A (B ∘ τ) y ω := by
  let e := τ⁻¹ * π
  have h1 : still e (G \ (S₁ ∪ S₂)) := fun i hi => by simp [e,he i hi]
  rw [show B ∘ π = (B ∘ τ) ∘ e by ext i; simp [e]]
  exact h.weight_comp hU h1

end Bulk.Turn

module

public import Bulk.ManyDemand
public import Bulk.TurnMix

/-! # Rank statistics — Integrating the flag estimate over all spectator paths and occupations -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Many

open Flock (ranked ranked_nn powerR_sum ProgramR)
open Surge
variable {zRank : ℕ} [NeZero zRank]

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j : ℕ} {X : Par} {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j} {q H : ℝ}

open PieceBounds

variable [NeZero X.N] [NeZero n] {b m k : ℕ} {p : ℝ}

lemma Precise.middle (hd : Precise zRank X b m k p) (h : Good X H j) (hv : Measurable X.v)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (ha : ∀ i, A i ∈ cell X.L)
    (B : Fin n → Space) (σ S₁ S₂ : Finset (Fin n)) (θ : Frozen n j G) :
    Ruling zRank b m k p (fun π V => ∫⁻ y, flagged X U V A (B ∘ π) σ G S₁ S₂ θ y) := by
  let e := Equiv.sumCompl (· ∈ G \ (S₁ ∪ S₂))
  have hm (π : Perm (Fin n)) V : Measurable (flagged X U V A (B ∘ π) σ G S₁ S₂ θ) :=
    measurable_flagged_comp hv hU V A (B ∘ π) σ S₁ S₂ (θ := fun _ => θ)
      measurable_const measurable_id
  simp_rw [lintegral_glue e (hm _ _)]
  refine Ruling.integral (f := fun η π V => ∫⁻ x,
    flagged X U V A (B ∘ π) σ G S₁ S₂ θ (merge (G \ (S₁ ∪ S₂)) x η)) ?_ ?_
  · intro π V
    have ht : Measurable fun t : Rest (G \ (S₁ ∪ S₂)) × ((G \ (S₁ ∪ S₂) : Finset (Fin n)) → Space) =>
        flagged X U V A (B ∘ π) σ G S₁ S₂ θ (merge _ t.2 t.1) :=
      (hm π V).comp (measurable_glue e measurable_snd measurable_fst)
    exact ht.lintegral_prod_right'
  · intro η
    rcases h.guard with hh|hr
    · simp_rw [free_integral h hh hv hU]
      exact hd.table h hh hv hU ha B _ _ _ _ _
    · simp_rw [free_gas h hv hU]
      exact hd.shielded h hr hv hU ha B _ _ _ _ _

lemma Precise.piece (hd : Precise zRank X b m k p) (h : Good X H j) (hv : Measurable X.v)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (ha : ∀ i, A i ∈ cell X.L)
    (B : Fin n → Space) (σ S₁ S₂ : Finset (Fin n)) :
    Ruling zRank b m k p (fun π V => ∫⁻ θ, ∫⁻ y, flagged X U V A (B ∘ π) σ G S₁ S₂ θ y) :=
  Ruling.integral (f := fun θ π V => ∫⁻ y, flagged X U V A (B ∘ π) σ G S₁ S₂ θ y)
    (fun π V => (measurable_flagged hv hU V A (B ∘ π) σ S₁ S₂).lintegral_prod_right')
    (hd.middle h hv hU ha B σ S₁ S₂)

variable {W : Mix n j} (h : Good X H j) (hv : Measurable X.v)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))

include h hv hw

lemma Precise.mix (hd : Precise zRank X b m k p)
    (ha : ∀ i, A i ∈ cell X.L) (B : Fin n → Space) :
    Ruling zRank b m k p (fun π V => cutFlags X W A (B ∘ π) V) := by
  unfold cutFlags
  refine Ruling.sum (f := fun (d : Finset (Fin n) × Finset (Fin n)) π V => ∑ S ∈ d.2.powerset ×ˢ d.2.powerset,
    ∫⁻ θ, ∫⁻ y, flagged X (W d.2) V A (B ∘ π) d.1 d.2 S.1 S.2 θ y) ?_
  intro d _
  exact Ruling.sum (f := fun (S : Finset (Fin n) × Finset (Fin n)) π V =>
    ∫⁻ θ, ∫⁻ y, flagged X (W d.2) V A (B ∘ π) d.1 d.2 S.1 S.2 θ y)
    (fun S _ => hd.piece h hv (hw d.2) ha B d.1 S.1 S.2)

end Bulk.Many

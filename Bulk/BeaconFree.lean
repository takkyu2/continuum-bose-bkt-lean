module

public import Bulk.BeaconObserve

/-! # Integrate the free midpoints with the three observables fixed -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn.Beacon
open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J b m k N : ℕ} {X : Par} {p q ε η D H r : ℝ}
    {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j}


open PieceBounds
variable [NeZero X.N]

lemma merge_off (I : Finset (Fin n)) (x : I → Space) (v : Rest I) :
    ∀ i ∉ I, merge I x v i = merge I 0 v i := by
  intro i hi
  let e := Equiv.sumCompl (· ∈ I)
  change glue e x v (e (.inr ⟨i,hi⟩)) = glue e 0 v (e (.inr ⟨i,hi⟩))
  simp

lemma observe_free (h : Good X H j) (hv : Measurable X.v)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U)
    (π : Perm (Fin n)) (l : Reading X.N) (θ : Frozen n j G)
    (v : Rest (G \ (S₁ ∪ S₂))) :
    (∫⁻ x, observe X U A (B ∘ π) σ G S₁ S₂ π l θ (merge (G \ (S₁ ∪ S₂)) x v)) =
      measureAt X σ G (S₁ ∪ S₂) A (B ∘ π) (merge _ 0 v) (outer G θ) π
        ((gas h hU σ S₁ S₂ A B (merge _ 0 v) (outer G θ)).total π) l := by
  have hz := free_gas (A:=A) (B:=B) (σ:=σ) (S₁:=S₁) (S₂:=S₂) h hv hU π ∅ θ v
  simp only [flagged,Finset.empty_subset,ite_true] at hz
  cases l with
  | flags V => exact free_gas h hv hU π V θ v
  | pairs =>
    simp only [observe,measureAt,reading,pairRate]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,hz]
  | count =>
    have he (x) := adm_congr (X:=X) (G:=G) (T:=S₁ ∪ S₂) (A:=A)
      (B:=B ∘ π) (ω:=outer G θ) (merge_off _ x v)
    simp only [observe,measureAt,reading,he]
    rw [lintegral_mul_const' _ _ (ENNReal.natCast_ne_top _),hz]

variable [NeZero n] {R : Setting}

lemma Fits.middle (h : Fits X R H j) (hv : Measurable X.v)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (ha : ∀ i, A i ∈ cell X.L)
    (B : Fin n → Space) (σ S₁ S₂ : Finset (Fin n)) (θ : Frozen n j G) :
    Estimate X R (fun π l => ∫⁻ y, observe X U A (B ∘ π) σ G S₁ S₂ π l θ y) := by
  let e := Equiv.sumCompl (· ∈ G \ (S₁ ∪ S₂))
  have hm (π : Perm (Fin n)) l : Measurable (observe X U A (B ∘ π) σ G S₁ S₂ π l θ) :=
    obs_meas hv hU (a:=fun _ => A) (e:=fun _ => B ∘ π) (θ:=fun _ => θ)
      measurable_const measurable_const measurable_const measurable_id σ S₁ S₂ π l
  simp_rw [lintegral_glue e (hm _ _)]
  refine Estimate.integral (f := fun v π l => ∫⁻ x,
    observe X U A (B ∘ π) σ G S₁ S₂ π l θ (merge (G \ (S₁ ∪ S₂)) x v)) ?_ ?_
  · intro π l
    have ht : Measurable fun t : Rest (G \ (S₁ ∪ S₂)) × ((G \ (S₁ ∪ S₂) : Finset (Fin n)) → Space) =>
        observe X U A (B ∘ π) σ G S₁ S₂ π l θ (merge _ t.2 t.1) :=
      (hm π l).comp (measurable_glue e measurable_snd measurable_fst)
    exact ht.lintegral_prod_right'
  · intro v
    simp_rw [observe_free h.good hv hU]
    exact h.table hv hU ha B _ _ _ _ _

end Bulk.Turn.Beacon

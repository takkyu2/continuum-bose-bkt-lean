module

public import Bulk.TurnApply

/-! # The unconstrained term is exactly the two-arm cut density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j : ℕ} {X : Par} {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j} {q H : ℝ}


variable [NeZero X.N] {b m k : ℕ} {p : ℝ}

abbrev Mix (n j : ℕ) := Finset (Fin n) → Weights n j

def cutFlags (X : Par) [NeZero X.N] (W : Mix n j) (A B : Fin n → Space)
    (V : Finset (Vertex X.N)) :=
  ∑ d : Finset (Fin n) × Finset (Fin n), ∑ S ∈ d.2.powerset ×ˢ d.2.powerset,
    ∫⁻ θ, ∫⁻ y, flagged X (W d.2) V A B d.1 d.2 S.1 S.2 θ y

variable {W : Mix n j} (h : Good X H j) (hv : Measurable X.v)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))

include h hv hw

lemma Demand.mix [NeZero n] (hd : Demand X b m k p)
    (ha : ∀ i, A i ∈ cell X.L) (B : Fin n → Space) :
    Claim b m k p (fun π V => cutFlags X W A (B ∘ π) V) := by
  unfold cutFlags
  refine Claim.sum (f := fun (d : Finset (Fin n) × Finset (Fin n)) π V => ∑ S ∈ d.2.powerset ×ˢ d.2.powerset,
    ∫⁻ θ, ∫⁻ y, flagged X (W d.2) V A (B ∘ π) d.1 d.2 S.1 S.2 θ y) ?_
  intro d _
  exact Claim.sum (f := fun (S : Finset (Fin n) × Finset (Fin n)) π V =>
    ∫⁻ θ, ∫⁻ y, flagged X (W d.2) V A (B ∘ π) d.1 d.2 S.1 S.2 θ y)
    (fun S _ => hd.piece h hv (hw d.2) ha B d.1 S.1 S.2)

lemma cutFlags_empty (ha : 0 ≤ X.α) (ha' : X.α ≤ 1) (A B : Fin n → Space) :
    cutFlags X W A B ∅ = ∫⁻ y, cutDensity X.v X.L X.h X.m j A B y := by
  have hm (d S : Finset (Fin n) × Finset (Fin n)) :=
    measurable_flagged hv (hw d.2) ∅ A B d.1 S.1 S.2
  have he (y : Fin n → Space) :
      cutDensity X.v X.L X.h X.m j A B y =
        ∑ d : Finset (Fin n) × Finset (Fin n), ∑ S ∈ d.2.powerset ×ˢ d.2.powerset,
          ∫⁻ θ, flagged X (W d.2) ∅ A B d.1 d.2 S.1 S.2 θ y := by
    simp only [flagged,Finset.empty_subset,ite_true]
    exact cutDensity_eq h.toScales hv ha ha' hw A B y
  have hm' (d S : Finset (Fin n) × Finset (Fin n)) : Measurable fun y =>
      ∫⁻ θ, flagged X (W d.2) ∅ A B d.1 d.2 S.1 S.2 θ y := (hm d S).lintegral_prod_left'
  simp_rw [he]
  rw [lintegral_finsetSum _ fun d _ =>
    Finset.measurable_fun_sum _ fun S _ => hm' d S]
  unfold cutFlags
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [lintegral_finsetSum _ fun S _ => hm' d S]
  exact Finset.sum_congr rfl fun S _ => lintegral_lintegral_swap (hm d S).aemeasurable

end Bulk.Turn

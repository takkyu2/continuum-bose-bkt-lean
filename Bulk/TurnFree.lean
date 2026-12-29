module

public import Bulk.TurnGas
public import Bulk.PieceBoundsSplit
public import Bulk.ArmExpansionTools

/-! # Integrating the free middle points while retaining the spectators -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j : ℕ} {X : Par} {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j} {q H : ℝ}


open PieceBounds

abbrev Rest (S : Finset (Fin n)) := {i // i ∉ S} → Space
def merge (S : Finset (Fin n)) := glue (Equiv.sumCompl (· ∈ S))

lemma expansion_glue {N : ℕ} {P : Piece (Fin n) N} {K M : ℕ}
    {s r ν lam L : ℝ} {a : Fin n → Fin 3 → ℤ} (hp : IsPiece K M s r ν lam a P)
    (hr : r = -1) (η : Rest P.free) :
    ∫⁻ x, P.density L r (merge P.free x η) =
      P.weight (merge P.free 0 η) *
        ∏ i ∈ P.free, ∫⁻ z, P.law (merge P.free 0 η) i z := by
  let e := Equiv.sumCompl (· ∈ P.free)
  have hh : IsSplit P e := ⟨fun i => i.property,fun i => i.property⟩
  have hm := measurable_specLaw_at hp e η
  have ht (x : P.free → Space) :
      P.density L r (merge P.free x η) = specWeight P e η * ∏ i, specLaw P e η i (x i) := by
    rw [show merge P.free = glue e from rfl,hh.density_glue hp,exclusionDensity]
    rw [ite_eq_left (fun i k _ => lt_of_lt_of_le (by rw [hr];norm_num : r < 0)
      (Unfold.torusNorm_nonneg _ _))]
  have hm' : Measurable fun x : P.free → Space => ∏ i, specLaw P e η i (x i) :=
    Finset.measurable_fun_prod _ fun i _ => (hm i).comp (measurable_pi_apply i)
  simp_rw [ht]
  rw [lintegral_const_mul _ hm',← Finset.prod_coe_sort]
  exact congrArg (specWeight P e η * ·) (ArmExpansion.lintegral_prod_apply
    (fun _ => (volume : Measure Space)) hm)

abbrev Frozen (n j : ℕ) (G : Finset (Fin n)) :=
  (Gᶜ : Finset (Fin n)) → (Fin j → Space) × (Fin j → Space)

variable [NeZero X.N]

lemma free_integral (h : Good X H j) (hh' : X.r₀ = -1) (hv : Measurable X.v)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U)
    (π : Perm (Fin n)) (V : Finset (Vertex X.N)) (θ : Frozen n j G)
    (η : Rest (G \ (S₁ ∪ S₂))) :
    (∫⁻ x, flagged X U V A (B ∘ π) σ G S₁ S₂ θ (merge (G \ (S₁ ∪ S₂)) x η)) =
      if V ⊆ flag X G (S₁ ∪ S₂) A (B ∘ π) (merge _ 0 η) (outer G θ) then
        (matrix h hU σ S₁ S₂ A B (merge _ 0 η) (outer G θ)).total π else 0 := by
  let P := piece X U σ G S₁ S₂ A (B ∘ π) (outer G θ)
  let e := Equiv.sumCompl (· ∈ P.free)
  have hh : IsSplit P e := ⟨fun i => i.property,fun i => i.property⟩
  have hp : IsPiece X.K X.M₁ X.s X.r₀ X.ν X.lam (fun i => squareOf X.s (A i)) P :=
    isPiece h.toScales hv hU
  have he (x : P.free → Space) : P.flag (merge P.free x η) = P.flag (merge P.free 0 η) :=
    (hh.outside hp x η).2.2
  change (∫⁻ x, if V ⊆ P.flag (merge P.free x η) then P.density X.L X.r₀ (merge P.free x η)
    else 0) = _
  simp_rw [he]
  rw [matrix_eq]
  change _ = if V ⊆ P.flag (merge P.free 0 η) then
    P.weight (merge P.free 0 η) * ∏ i ∈ P.free, ∫⁻ z, P.law (merge P.free 0 η) i z else 0
  by_cases hc : V ⊆ P.flag (merge P.free 0 η)
  · simp only [ite_eq_left hc]
    exact expansion_glue hp hh' η
  · simp only [ite_eq_right hc,lintegral_zero]

lemma free_gas (h : Good X H j) (hv : Measurable X.v)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U)
    (π : Perm (Fin n)) (V : Finset (Vertex X.N)) (θ : Frozen n j G)
    (η : Rest (G \ (S₁ ∪ S₂))) :
    (∫⁻ x, flagged X U V A (B ∘ π) σ G S₁ S₂ θ (merge (G \ (S₁ ∪ S₂)) x η)) =
      if V ⊆ flag X G (S₁ ∪ S₂) A (B ∘ π) (merge _ 0 η) (outer G θ) then
        (gas h hU σ S₁ S₂ A B (merge _ 0 η) (outer G θ)).total π else 0 := by
  let P := piece X U σ G S₁ S₂ A (B ∘ π) (outer G θ)
  let e := Equiv.sumCompl (· ∈ P.free)
  have hh : IsSplit P e := ⟨fun i => i.property,fun i => i.property⟩
  have hp : IsPiece X.K X.M₁ X.s X.r₀ X.ν X.lam (fun i => squareOf X.s (A i)) P :=
    isPiece h.toScales hv hU
  have he (x : P.free → Space) : P.flag (merge P.free x η) = P.flag (merge P.free 0 η) :=
    (hh.outside hp x η).2.2
  change (∫⁻ x, if V ⊆ P.flag (merge P.free x η) then P.density X.L X.r₀ (merge P.free x η)
    else 0) = _
  simp_rw [he]
  rw [gas_total h hU hv]
  change _ = if V ⊆ P.flag (merge P.free 0 η) then
    specWeight P e η * ∫⁻ x, exclusionDensity X.L X.r₀ (specLaw P e η) x else 0
  by_cases hc : V ⊆ P.flag (merge P.free 0 η)
  · simp only [ite_eq_left hc]
    have hm := Choice.measurable_exclusionDensity X.L X.r₀ (measurable_specLaw_at hp e η)
    rw [← lintegral_const_mul _ hm]
    exact lintegral_congr fun x => hh.density_glue hp _ _ x η
  · simp only [ite_eq_right hc,lintegral_zero]

end Bulk.Turn

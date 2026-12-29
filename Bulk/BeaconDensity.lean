module

public import Bulk.BeaconCut

/-! # Resolve the two-arm density at a fixed test of the independent marks -/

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


lemma density_moment [NeZero X.N] (hX : Scales X H j) (hv : Measurable X.v)
    {U : Finset (Fin n) → Weights n j}
    (hU : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (U G)) (A b y : Fin n → Space)
    {F : Finset (Fin n) → ℝ≥0∞} (hF : ∀ σ, F σ ≠ ⊤) :
    cutDensity X.v X.L X.h X.m j A b y * (∑ σ, ENNReal.ofReal (markWeight X.α σ) * F σ) =
      ∑ p : Finset (Fin n) × Finset (Fin n), ∑ S ∈ p.2.powerset ×ˢ p.2.powerset,
        ∫⁻ θ, (piece X (U p.2) p.1 p.2 S.1 S.2 A b (outer p.2 θ)).density X.L X.r₀ y * F p.1 := by
  classical
  have hE := Unfold.measurable_energy (ι := Fin n) hv X.L X.m
  have hE0 := Unfold.energy_nonneg X.v X.L X.m (ι := Fin n)
  have h1 := pathInt_pathInt (j := j) hv A b y (Φ := fun _ _ => 1) measurable_const
  simp_rw [Cut.pathInt_const hE hE0 hX.step, mul_one] at h1
  have h2 := lintegral_full_mul (j := j) hv hX.step.le A b y (Ψ := fun σ _ _ => F σ)
    fun _ => measurable_const
  have hn : (∑ σ, ENNReal.ofReal (markWeight X.α σ) * F σ) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun σ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hF σ)
  unfold cutDensity
  rw [h1,← lintegral_mul_const' _ _ hn,h2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun G _ => ?_
  dsimp only
  rw [Finset.sum_product]
  have h3 : ∀ S₁ S₂, Measurable fun θ : (Gᶜ : Finset (Fin n)) → (Fin j → Space) × (Fin j → Space) =>
      (piece X (U G) σ G S₁ S₂ A b (outer G θ)).density X.L X.r₀ y := fun S₁ S₂ =>
    measurable_density hv (hU G) σ S₁ S₂ (A := fun _ => A) (b := fun _ => b) (y := fun _ => y)
      measurable_const measurable_const measurable_const (measurable_outer G)
  simp_rw [lintegral_mul_const' _ _ (hF σ),← Finset.sum_mul,← lintegral_finsetSum _ fun S₂ _ => h3 _ S₂]
  rw [← lintegral_finsetSum _ fun S₁ _ => Finset.measurable_fun_sum _ fun S₂ _ => h3 S₁ S₂]
  rw [← lintegral_mul_const' _ _ (hF σ)]
  refine lintegral_congr fun θ => ?_
  have h4 := lintegral_inner (σ := σ) (A := A) (b := b) (y := y) (θ := θ) hX hv (hU G)
  simp_rw [mul_one] at h4
  simp_rw [← mul_assoc]
  rw [lintegral_mul_const' _ _ (hF σ),h4]

end Bulk.Turn.Beacon

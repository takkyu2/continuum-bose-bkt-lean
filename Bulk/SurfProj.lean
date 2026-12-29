module

public import Bulk.SurfMix

/-! # Coordinate averages are commuting orthogonal projections -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset
open scoped ENNReal Nat
variable {ι S Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S] [MeasurableSpace Ω]
  {ν : Measure S} [IsProbabilityMeasure ν] {μ : Measure Ω} [SigmaFinite μ]
  {A B : Finset ι} {c u : ℝ≥0∞}

def proj (ν : Measure S) (A : Finset ι) (f : (ι → S) → ℝ≥0∞) (X : ι → S) :=
  ∫⁻ Y, f (mix A X Y) ∂law ν ι

variable {f g : (ι → S) → ℝ≥0∞}

lemma proj_meas (A : Finset ι) (hf : Measurable f) : Measurable (proj ν A f) :=
  (hf.comp (mix_meas A measurable_fst measurable_snd)).lintegral_prod_right'

lemma self_adjoint (A : Finset ι) (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ X, proj ν A f X * g X ∂law ν ι = ∫⁻ X, f X * proj ν A g X ∂law ν ι := by
  let h := fun p : (ι → S) × (ι → S) => f p.1 * g (mix A p.1 p.2)
  have hh : Measurable h :=
    (hf.comp measurable_fst).mul (hg.comp (mix_meas A measurable_fst measurable_snd))
  have he := (flip_pres ν A).lintegral_comp hh
  erw [lintegral_prod _ (hh.comp (flip_pres ν A).measurable).aemeasurable,
    lintegral_prod _ hh.aemeasurable] at he
  have hu (X Y : ι → S) : mix A (mix A X Y) (mix A Y X) = X := by
    funext i;by_cases hi : i ∈ A <;> simp [mix,hi]
  simp only [h,Function.comp_apply,flip,hu] at he
  have hm (u : (ι → S) → ℝ≥0∞) (h : Measurable u) (X : ι → S) :
      Measurable fun Y => u (mix A X Y) := h.comp (mix_meas A measurable_const measurable_id)
  simp_rw [lintegral_mul_const _ (hm f hf _),lintegral_const_mul _ (hm g hg _)] at he
  exact he

lemma project (A B : Finset ι) (hf : Measurable f) :
    proj ν A (proj ν B f) = proj ν (A ∪ B) f := by
  funext X
  have hm : Measurable fun Y => f (mix (A ∪ B) X Y) :=
    hf.comp (mix_meas _ measurable_const measurable_id)
  have hu := (marginal ν B).lintegral_comp hm
  erw [lintegral_prod _ (hm.comp (marginal ν B).measurable).aemeasurable] at hu
  simp only [proj,mix_union,Function.comp_apply] at hu ⊢
  exact hu

lemma overlap (A B : Finset ι) (hf : Measurable f) :
    ∫⁻ X, proj ν A f X * proj ν B f X ∂law ν ι =
      ∫⁻ X, f X * proj ν (A ∪ B) f X ∂law ν ι := by
  rw [self_adjoint A hf (proj_meas B hf), project A B hf]

end Bulk.Surf

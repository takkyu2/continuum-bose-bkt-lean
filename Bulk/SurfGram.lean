module

public import Bulk.SurfProj
public import Bulk.SurfPoly

/-! # Squared norms of averages of the half-time kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset
open scoped ENNReal Nat
variable {ι S Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S] [MeasurableSpace Ω]
  {ν : Measure S} [IsProbabilityMeasure ν] {μ : Measure Ω} [SigmaFinite μ]
  {A B : Finset ι} {c u : ℝ≥0∞}

variable {F : (ι → S) → Ω → ℝ≥0∞} {G : (ι → S) → (ι → S) → ℝ≥0∞}

def raw (ν : Measure S) (G : (ι → S) → (ι → S) → ℝ≥0∞) (A : Finset ι) :=
  ∫⁻ X, ∫⁻ Y, G X (mix A X Y) ∂law ν ι ∂law ν ι

def arm (ν : Measure S) (F : (ι → S) → Ω → ℝ≥0∞) (A : Finset ι)
    (p : Ω × (ι → S)) := proj ν A (fun Y => F Y p.1) p.2

lemma arm_meas (hF : Measurable (Function.uncurry F)) (A : Finset ι) :
    Measurable (arm ν F A) := by
  have h : Measurable fun p : (Ω × (ι → S)) × (ι → S) =>
      F (mix A p.1.2 p.2) p.1.1 :=
    hF.comp ((mix_meas A measurable_fst.snd measurable_snd).prodMk measurable_fst.fst)
  exact h.lintegral_prod_right'

lemma raw_gram (hF : Measurable (Function.uncurry F))
    (h : ∀ X Y, G X Y = ∫⁻ Z, F X Z * F Y Z ∂μ) (A : Finset ι) :
    raw ν G A = ∫⁻ Z, ∫⁻ X, F X Z * proj ν A (fun Y => F Y Z) X ∂law ν ι ∂μ := by
  have hf : Measurable fun p : (ι → S) × (ι → S) => G p.1 (mix A p.1 p.2) := by
    simp_rw [h]
    refine Measurable.lintegral_prod_right' (f:=fun p : ((ι → S) × (ι → S)) × Ω =>
      F p.1.1 p.2 * F (mix A p.1.1 p.1.2) p.2) ?_
    exact (hF.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hF.comp ((mix_meas A measurable_fst.fst measurable_fst.snd).prodMk measurable_snd))
  rw [raw, ← lintegral_prod _ hf.aemeasurable]
  simp_rw [h]
  have hm : Measurable fun p : ((ι → S) × (ι → S)) × Ω =>
      F p.1.1 p.2 * F (mix A p.1.1 p.1.2) p.2 :=
    (hF.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hF.comp ((mix_meas A measurable_fst.fst measurable_fst.snd).prodMk measurable_snd))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun Z => ?_
  have hv : Measurable (fun X => F X Z) := hF.comp measurable_prodMk_right
  have hu : Measurable fun p : (ι → S) × (ι → S) => F p.1 Z * F (mix A p.1 p.2) Z :=
    (hv.comp measurable_fst).mul (hv.comp (mix_meas A measurable_fst measurable_snd))
  rw [lintegral_prod _ hu.aemeasurable]
  refine lintegral_congr fun X => ?_
  have hW : Measurable (fun Y => F (mix A X Y) Z) :=
    hv.comp (mix_meas A measurable_const measurable_id)
  exact lintegral_const_mul (F X Z) hW

lemma inner (hF : Measurable (Function.uncurry F))
    (h : ∀ X Y, G X Y = ∫⁻ Z, F X Z * F Y Z ∂μ) (A B : Finset ι) :
    ∫⁻ p, arm ν F A p * arm ν F B p ∂μ.prod (law ν ι) = raw ν G (A ∪ B) := by
  erw [raw_gram hF h,lintegral_prod _ ((arm_meas hF A).mul (arm_meas hF B)).aemeasurable]
  exact lintegral_congr fun Z => overlap A B (hF.comp measurable_prodMk_right)

end Bulk.Surf

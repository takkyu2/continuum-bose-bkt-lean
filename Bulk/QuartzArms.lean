module

public import Bulk.IrisUnion
public import Bulk.ArmsCutPath

/-! # An additive comparison for the two arms at fixed anchors -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Quartz
open MeasureTheory Set Classical Block Route Survive Turn Turn.Beacon
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D B : ℝ}
open Cut Limit
open scoped Nat


lemma lift_gap {Ω : Type*} [MeasurableSpace Ω] {a f g : Ω → ℝ≥0∞} {c : ℝ≥0∞}
    (μ : Measure Ω) (hc : c ≠ ⊤) (hf : Measurable f)
    (h : ∀ x, a x * c ≤ f x + g x * c) :
    (∫⁻ x, a x ∂μ) * c ≤ (∫⁻ x, f x ∂μ) + (∫⁻ x, g x ∂μ) * c := by
  rw [← lintegral_mul_const' _ _ hc,← lintegral_mul_const' _ _ hc,← lintegral_add_left hf]
  exact lintegral_mono h

lemma between (hv : Measurable X.v) (q : ℝ) (A B : Place n) :
    Measurable fun y => pathInt (energy X.v X.L X.m) X.h j A y (fun P =>
      pathInt (energy X.v X.L X.m) X.h j y B fun Q => mean X q P Q B) := by
  have he := Unfold.measurable_energy (ι:=Fin n) hv X.L X.m
  refine ArmsCut.measurable_pathInt_comp he _ _ (f:=fun _ => A) (g:=id)
    (Φ:=fun y P => pathInt (energy X.v X.L X.m) X.h j y B fun Q => mean X q P Q B)
    measurable_const measurable_id ?_
  exact ArmsCut.measurable_pathInt_comp he _ _ (f:=Prod.fst) (g:=fun _ => B)
    (Φ:=fun x Q => mean X q x.2 Q B) measurable_fst measurable_const
    (mean_meas hv q (measurable_snd.comp measurable_fst) measurable_snd
      (B:=fun _ => B) measurable_const)

lemma arms (hv : Measurable X.v) (ht : 0 < X.h) (q δ : ℝ) (j : ℕ) (A B : Place n) :
    (∫⁻ y, cutDensity X.v X.L X.h X.m j A B y) * ENNReal.ofReal (Iris.face X.α δ n) ≤
      armsMean X.v X.L X.h X.m j A B (fun P Q => mean X q P Q B) +
      armsMean X.v X.L X.h X.m j A B (fun P Q => Iris.low X q δ P Q B) *
        ENNReal.ofReal (Iris.face X.α δ n) := by
  refine lift_gap volume ENNReal.ofReal_ne_top (between hv q A B) fun y => ?_
  have hE := Unfold.measurable_energy (ι := Fin n) hv X.L X.m
  have hE0 := Unfold.energy_nonneg X.v X.L X.m (ι := Fin n)
  have h1 := pathInt_pathInt (j := j) hv A B y (Φ := fun _ _ => 1) measurable_const
  simp_rw [Cut.pathInt_const hE hE0 ht, mul_one] at h1
  have h₂ : Measurable (Function.uncurry fun P Q : Arms n j => mean X q P Q B) :=
    mean_meas (B:=fun _ => B) hv q measurable_fst measurable_snd measurable_const
  have h₃ : Measurable (Function.uncurry fun P Q : Arms n j => Iris.low X q δ P Q B) :=
    Measurable.ite (measurableSet_lt h₂ measurable_const) measurable_const measurable_const
  unfold cutDensity
  rw [h1,pathInt_pathInt hv A B y h₂,pathInt_pathInt hv A B y h₃]
  have hP := measurable_fstArm (j := j) (A := fun _ => A) (ω := fun ω : Inner (Fin n) j => ω)
    measurable_const measurable_id
  have hQ := measurable_sndArm (j := j) (y := fun _ => y) (ω := fun ω : Inner (Fin n) j => ω)
    measurable_const measurable_id
  refine lift_gap volume ENNReal.ofReal_ne_top
    ((measurable_full hv A B y).mul (mean_meas hv q hP hQ (B:=fun _ => B) measurable_const)) ?_
  intro ω
  unfold Iris.low
  split
  · rw [mul_one]
    exact le_add_left le_rfl
  next hg => simpa using mul_le_mul_right (le_of_not_gt hg) (full X A B y ω)

end Bulk.Quartz

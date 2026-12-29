module

public import Bulk.RibbonNice

/-! # Resampling an arbitrary set of independent coordinates -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
variable {ι S : Type} [DecidableEq ι] [MeasurableSpace S] {D : Finset ι}
  {X Y : ι → S} {i : ι}

def reset (D : Finset ι) (X Y : ι → S) (i : ι) := if i ∈ D then Y i else X i

omit [MeasurableSpace S] in
lemma reset_in (h : i ∈ D) : reset D X Y i = Y i := ite_eq_left h

omit [MeasurableSpace S] in
lemma reset_out (h : i ∉ D) : reset D X Y i = X i := ite_eq_right h

@[fun_prop] lemma measurable_reset {α : Type} [MeasurableSpace α] {f g : α → ι → S}
    (D : Finset ι) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => reset D (f a) (g a) := by
  apply Measurable.of_eval
  intro i
  unfold reset
  by_cases h : i ∈ D <;> simp [h] <;> fun_prop

variable [Fintype ι] (ν : Measure S) [IsProbabilityMeasure ν]

abbrev joint (ι : Type) [Fintype ι] (ν : Measure S) := Measure.pi (fun _ : ι => ν)

lemma reset_map (D : Finset ι) :
    MeasurePreserving (fun p : (ι → S) × (ι → S) => reset D p.1 p.2)
      ((joint ι ν).prod (joint ι ν)) (joint ι ν) := by
  refine ⟨by fun_prop, (Measure.pi_eq fun s hs => ?_).symm⟩
  let a := fun i => if i ∈ D then Set.univ else s i
  let b := fun i => if i ∈ D then s i else Set.univ
  have he : (fun p : (ι → S) × (ι → S) => reset D p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi a) ×ˢ (Set.univ.pi b) := by
    ext ⟨X,Y⟩
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_univ_pi]
    constructor
    · intro h
      constructor <;> intro i <;> by_cases hi : i ∈ D <;>
        simp [a,b,hi] <;> simpa [reset,hi] using h i
    rintro ⟨h,g⟩ i
    by_cases hi : i ∈ D
    · simpa [b,reset,hi] using g i
    simpa [a,reset,hi] using h i
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs),he,Measure.prod_prod,
    Measure.pi_pi,Measure.pi_pi,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by by_cases hi : i ∈ D <;> simp [a,b,hi]

def fresh (D : Finset ι) (f : (ι → S) → ℝ) (X : ι → S) :=
  ∫ Y, f (reset D X Y) ∂joint ι ν

variable {f g : (ι → S) → ℝ}

lemma fresh_nice (D : Finset ι) (hf : Nice f) : Nice (fresh ν D f) :=
  Nice.marginal (joint ι ν) (F:=fun X Y => f (reset D X Y))
    (hf.comp (measurable_reset D measurable_fst measurable_snd))

omit [IsProbabilityMeasure ν] in
lemma fresh_same {Z : ι → S} (h : ∀ i ∉ D, X i = Z i) (f : (ι → S) → ℝ) :
    fresh ν D f X = fresh ν D f Z := by
  have he (Y : ι → S) : reset D X Y = reset D Z Y := by
    funext i
    by_cases hi : i ∈ D <;> simp [reset,hi,h]
  simp only [fresh,he]

lemma integral_fresh (D : Finset ι) (hf : Nice f) :
    ∫ X, fresh ν D f X ∂joint ι ν = ∫ X, f X ∂joint ι ν := by
  have h := reset_map ν D
  conv_rhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable hf.meas.aestronglyMeasurable,
    integral_prod _ ((hf.comp h.measurable).int _)]
  rfl

omit [IsProbabilityMeasure ν] in
lemma fresh_nn (D : Finset ι) (hf : ∀ X, 0 ≤ f X) (X : ι → S) : 0 ≤ fresh ν D f X :=
  integral_nonneg (fun _ => hf _)

lemma fresh_mono (D : Finset ι) (hf : Nice f) (hg : Nice g)
    (h : ∀ Y, f (reset D X Y) ≤ g (reset D X Y)) :
    fresh ν D f X ≤ fresh ν D g X :=
  integral_mono ((hf.comp (measurable_reset D measurable_const measurable_id)).int _)
    ((hg.comp (measurable_reset D measurable_const measurable_id)).int _) h

lemma fresh_one (i : ι) (hf : Nice f) (X : ι → S) :
    fresh ν {i} f X = ∫ y, f (Function.update X i y) ∂ν := by
  have he (Y : ι → S) : reset {i} X Y = Function.update X i (Y i) := by
    funext j
    by_cases h : j = i <;> simp [reset,h]
  have h := measurePreserving_eval (fun _ : ι => ν) i
  simp only [fresh,he]
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable
    (hf.meas.comp (show Measurable (Function.update X i) by fun_prop)).aestronglyMeasurable).symm

end Bulk.Ribbon

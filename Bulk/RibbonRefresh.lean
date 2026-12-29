module

public import Bulk.RibbonFresh

/-! # Local integration, composition and independent factors -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

variable {ι S : Type} [DecidableEq ι] {D E : Finset ι}
  {f g : (ι → S) → ℝ} {X : ι → S}

def away (D : Finset ι) (f : (ι → S) → ℝ) := ∀ X Y, f (reset D X Y) = f X

lemma away.mono (hf : away D f) (h : E ⊆ D) : away E f := by
  intro X Y
  rw [← hf X (reset E X Y)]
  congr 1
  funext i
  by_cases hi : i ∈ D
  · simp [reset,hi]
  have hh : i ∉ E := fun e => hi (h e)
  simp [reset,hi,hh]

lemma away.mul (hf : away D f) (hg : away D g) : away D (fun X => f X*g X) :=
  fun X Y => congrArg₂ (· * ·) (hf X Y) (hg X Y)

variable [MeasurableSpace S] [Fintype ι] (ν : Measure S)

lemma fresh_away (D : Finset ι) (f : (ι → S) → ℝ) : away D (fresh ν D f) :=
  fun _ _ => fresh_same ν (fun _ hi => reset_out hi) _

lemma fresh_pull {c : ℝ} (h : ∀ Y, f (reset D X Y) = c*g (reset D X Y)) :
    fresh ν D f X = c*fresh ν D g X := by
  simp only [fresh,h,integral_const_mul]

lemma fresh_right (hf : away D f) (g : (ι → S) → ℝ) (X : ι → S) :
    fresh ν D (fun Z => f Z*g Z) X = f X * fresh ν D g X :=
  fresh_pull ν (fun _ => congrArg (· * _) (hf _ _))

lemma fresh_left (f : (ι → S) → ℝ) (hg : away D g) (X : ι → S) :
    fresh ν D (fun Z => f Z*g Z) X = fresh ν D f X * g X := by
  simpa only [mul_comm] using fresh_right ν hg f X

variable [IsProbabilityMeasure ν]

lemma fresh_add (D : Finset ι) (hf : Nice f) (hg : Nice g) (X : ι → S) :
    fresh ν D (fun Z => f Z+g Z) X = fresh ν D f X + fresh ν D g X := by
  exact integral_add ((hf.comp (measurable_reset D measurable_const measurable_id)).int _)
    ((hg.comp (measurable_reset D measurable_const measurable_id)).int _)

lemma fresh_union (D E : Finset ι) (hf : Nice f) (X : ι → S) :
    fresh ν (D ∪ E) f X = fresh ν D (fresh ν E f) X := by
  have he (Y Z : ι → S) : reset (D ∪ E) X (reset E Y Z) = reset E (reset D X Y) Z := by
    funext i
    by_cases h : i ∈ E <;> simp [reset,h]
  have hn : Nice (fun Y => f (reset (D ∪ E) X Y)) :=
    hf.comp (measurable_reset _ measurable_const measurable_id)
  have ht := integral_fresh ν E hn
  unfold fresh at *
  simp_rw [he] at ht
  exact ht.symm

lemma fresh_prod (hf : Nice f) (hg : Nice g) (h : away E f) (l : away D g) (X : ι → S) :
    fresh ν (D ∪ E) (fun Z => f Z*g Z) X = fresh ν D f X * fresh ν E g X := by
  have h' : away D (fresh ν E g) := by
    intro U Y
    have he (Z : ι → S) : reset E (reset D U Y) Z =
        reset D (reset E U Z) (reset E Y Z) := by
      funext i
      by_cases h : i ∈ E <;> simp [reset,h]
    simp only [fresh,he,l _ _]
  rw [fresh_union ν D E (hf.mul hg)]
  simp_rw [show fresh ν E (fun Z => f Z*g Z) = fun X => f X * fresh ν E g X from
    funext (fresh_right ν h g)]
  exact fresh_left ν f h' X

end Bulk.Ribbon

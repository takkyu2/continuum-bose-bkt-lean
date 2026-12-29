module

public import Bulk.Chessboard
public import Bulk.UnfoldLegs

/-! # Independent uniform replacement of a subset of particle coordinates -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset
open scoped ENNReal Nat
variable {ι S Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S] [MeasurableSpace Ω]
  {ν : Measure S} [IsProbabilityMeasure ν] {μ : Measure Ω} [SigmaFinite μ]
  {A B : Finset ι} {c u : ℝ≥0∞}

abbrev law (ν : Measure S) (ι : Type*) [Fintype ι] := Measure.pi fun _ : ι => ν

def mix (A : Finset ι) (X Y : ι → S) (i : ι) := if i ∈ A then Y i else X i

lemma mix_meas (A : Finset ι) {X Y : Ω → ι → S} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun w => mix A (X w) (Y w)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : i ∈ A
  · simpa only [mix,if_pos h,Function.comp_def] using (measurable_pi_apply i).comp hY
  · simpa only [mix,if_neg h,Function.comp_def] using (measurable_pi_apply i).comp hX

lemma mix_union (A B : Finset ι) (X Y Z : ι → S) :
    mix B (mix A X Y) Z = mix (A ∪ B) X (mix B Y Z) := by
  ext i
  simp [mix]
  split_ifs <;> tauto

def flip (A : Finset ι) (p : (ι → S) × (ι → S)) :=
  (mix A p.1 p.2, mix A p.2 p.1)

lemma flip_pres (ν : Measure S) [IsProbabilityMeasure ν] (A : Finset ι) :
    MeasurePreserving (flip A) ((law ν ι).prod (law ν ι)) ((law ν ι).prod (law ν ι)) := by
  let e := fun i : ι => if i ∈ A then Prod.swap (α:=S) (β:=S) else id
  have h (i : ι) : MeasurePreserving (e i) (ν.prod ν) (ν.prod ν) := by
    unfold e; split
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have g := measurePreserving_pi (fun _ : ι => ν.prod ν) (fun _ => ν.prod ν) h
  have f := measurePreserving_arrowProdEquivProdArrow S S ι (fun _ => ν) (fun _ => ν)
  have hc := f.comp (g.comp f.symm)
  convert hc using 1
  funext p
  apply Prod.ext <;> funext i
  · change mix A p.1 p.2 i = (e i (p.1 i,p.2 i)).1
    simp only [mix,e];split <;> rfl
  · change mix A p.2 p.1 i = (e i (p.1 i,p.2 i)).2
    simp only [mix,e];split <;> rfl

lemma marginal (ν : Measure S) [IsProbabilityMeasure ν] (A : Finset ι) :
    MeasurePreserving (fun p : (ι → S) × (ι → S) => mix A p.1 p.2)
      ((law ν ι).prod (law ν ι)) (law ν ι) :=
  measurePreserving_fst.comp (flip_pres ν A)

end Bulk.Surf

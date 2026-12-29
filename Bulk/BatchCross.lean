module

public import Bulk.BatchNormalize

/-! # A coupling invariant in one argument -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

variable {X : Type} [MeasureSpace X] {R : X → X → Prop} {d s : X → ℝ}
  {g : X → ℂ} {p : ℝ}
variable {Y : Type} [MeasureSpace Y] [SFinite (volume : Measure Y)]
  {e t : Y → ℝ} {w : X → Y → ℝ} {G : X → Y → ℂ} {q : ℝ}

structure Cross (R : X → X → Prop) (w : X → Y → ℝ) : Prop where
  meas : Measurable (Function.uncurry w)
  still : ∀ y, Still R (fun x => w x y)
  nn : ∀ x y, 0 ≤ w x y
  le : ∀ x y, w x y ≤ 1

def left (d : X → ℝ) (w : X → Y → ℝ) (y : Y) (x : X) := d x * w x y
def right (e : Y → ℝ) (w : X → Y → ℝ) (x : X) (y : Y) := e y * w x y

def mass (d : X → ℝ) (w : X → Y → ℝ) (y : Y) := ∫ x, left d w y x

def total (e : Y → ℝ) (w : X → Y → ℝ) (x : X) := ∫ y, right e w x y

lemma Cross.total (hw : Cross R w) (he : Weight e) : Measurable (Batch.total e w) := by
  have h : Measurable (Function.uncurry (right e w)) :=
    (he.meas.comp measurable_snd).mul hw.meas
  exact h.stronglyMeasurable.integral_prod_right.measurable

lemma Cross.price (hw : Cross R w) (he : Weight e) (ht : Measurable t)
    (hg : Measurable (Function.uncurry G)) :
    Measurable fun x => flow (right e w x) t (G x) := by
  have h : Measurable (Function.uncurry fun x y =>
      ((right e w x y):ℂ)*signal t (G x) y) :=
    (((he.meas.comp measurable_snd).mul hw.meas).complex_ofReal).mul
      ((wave_continuous.measurable.comp (ht.comp measurable_snd)).mul hg)
  exact h.stronglyMeasurable.integral_prod_right.measurable

lemma Cross.probe (hw : Cross R w) (he : Weight e) (ht : Measurable t)
    (hg : Measurable (Function.uncurry G)) (hr : ∀ y, Still R (fun x => G x y))
    (q : ℝ) : Probe R (fun x => normalize (q*Batch.total e w x)
        (flow (right e w x) t (G x))) := by
  apply normalized ((hw.total he).const_mul q) (hw.price he ht hg)
  · intro x x' h
    have hw' : right e w x' = right e w x := funext fun y => congrArg (e y * ·) (hw.still y x x' h)
    simp only [Batch.total,hw']
  · intro x x' h
    have hw' : right e w x' = right e w x := funext fun y => congrArg (e y * ·) (hw.still y x x' h)
    have hg' : G x' = G x := funext fun y => hr y x x' h
    simp only [hw',hg']

end Bulk.Batch

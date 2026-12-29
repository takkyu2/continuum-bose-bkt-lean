module

public import Bulk.BatchCross

/-! # Joint integrability and disintegration over either set of labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

variable {X : Type} [MeasureSpace X] {R : X → X → Prop} {d s : X → ℝ}
  {g : X → ℂ} {p : ℝ}
variable {Y : Type} [MeasureSpace Y] [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)]
  {e t : Y → ℝ} {w : X → Y → ℝ} {G : X → Y → ℂ} {q : ℝ}

def joint (d : X → ℝ) (e : Y → ℝ) (w : X → Y → ℝ) (u : X × Y) :=
  d u.1 * right e w u.1 u.2

omit [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)] [MeasureSpace X] [MeasureSpace Y] in
lemma joint_flip (d : X → ℝ) (e : Y → ℝ) (w : X → Y → ℝ) (x : X) (y : Y) :
    joint d e w (x,y) = e y * left d w y x := by
  simp only [joint,left,right];ring

omit [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)] in
lemma Cross.joint_weight (hw : Cross R w) (hd : Weight d) (he : Weight e) :
    Weight (joint d e w) := by
  have hm : Measurable (joint d e w) := (hd.meas.comp measurable_fst).mul
    ((he.meas.comp measurable_snd).mul hw.meas)
  have hn (u : X × Y) : 0 ≤ joint d e w u :=
    mul_nonneg (hd.nn _) (mul_nonneg (he.nn _) (hw.nn _ _))
  refine ⟨hm,hn,(hd.int.mul_prod he.int).mono' hm.aestronglyMeasurable ?_⟩
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_of_nonneg (hn u)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (he.nn _) (hw.le _ _)) (hd.nn _)

lemma Cross.marginal (hw : Cross R w) (hd : Weight d) (he : Weight e) :
    Integrable (fun y => e y * mass d w y) ∧
      ∫ y, e y * mass d w y = ∫ u, joint d e w u := by
  have hi := (hw.joint_weight hd he).int
  have eq (y : Y) : (∫ x, joint d e w (x,y)) = e y * mass d w y := by
    simp_rw [joint_flip,integral_const_mul];rfl
  have h0 := Integrable.integral_prod_right hi
  have h1 := integral_prod_symm _ hi
  simp_rw [eq] at h0 h1
  exact ⟨h0,h1.symm⟩

lemma Cross.left_damp (hw : Cross R w) (hd : Weight d) (he : Weight e)
    (h : ∀ y, e y ≠ 0 → Damp R (left d w y) s p) (hg : Probe R g) :
    ‖∫ y, (e y:ℂ)*flow (left d w y) s g‖ ≤ p * ∫ u, joint d e w u := by
  obtain ⟨hi,heq⟩ := hw.marginal hd he
  rw [← heq,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul p) (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (he.nn _)]
  by_cases h0 : e y = 0
  · simp [h0]
  exact (mul_le_mul_of_nonneg_left (h y h0 g hg) (he.nn y)).trans_eq (by unfold mass;ring)

end Bulk.Batch

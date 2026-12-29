module

public import Bulk.BatchJoint

/-! # Evaluating the current phase after conditioning a disjoint batch -/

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

lemma Cross.discharge (hw : Cross R w) (hd : Weight d) (he : Weight e)
    (hs : Measurable s) (ht : Measurable t)
    (hg : Measurable (Function.uncurry G)) (hG : ∀ x y, ‖G x y‖ ≤ 1) :
    flow (joint d e w) (fun u => s u.1 + t u.2) (Function.uncurry G) =
      ∫ x, (d x:ℂ)*wave (s x)*flow (right e w x) t (G x) := by
  have h : Probe (fun _ _ => False) (Function.uncurry G) :=
    ⟨hg,fun _ _ h => h.elim,fun _ => hG _ _⟩
  have hf := (hw.joint_weight hd he).flow_int
    ((hs.comp measurable_fst).add (ht.comp measurable_snd)) h
  unfold flow
  erw [integral_prod _ hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [signal,joint,Function.uncurry,Pi.add_apply,Function.comp_apply,wave_add,Complex.ofReal_mul]
  ring

lemma Cross.transfer (hw : Cross R w) (hd : Weight d) (he : Weight e)
    (hs : Measurable s) (hg : Probe R g) :
    (∫ x, (d x:ℂ)*wave (s x)*(Batch.total e w x:ℂ)*g x) =
      ∫ y, (e y:ℂ)*flow (left d w y) s g := by
  have hp : Probe (fun _ _ => False) (fun u : X × Y => g u.1) :=
    ⟨hg.meas.comp measurable_fst,fun _ _ h => h.elim,fun u => hg.small _⟩
  have hi := (hw.joint_weight hd he).flow_int (hs.comp measurable_fst) hp
  refine Eq.trans ?_ (Eq.trans ((integral_prod _ hi).symm.trans (integral_prod_symm _ hi)) ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have cast (f : Y → ℝ) (hf : Integrable f volume) : Complex.ofReal (∫ y, f y) = ∫ y, (f y:ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm (μ := volume) hf).symm
    rw [Batch.total,cast (right e w x) ?_]
    · rw [← integral_const_mul,← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [signal,joint,Function.comp_apply,Complex.ofReal_mul]
      ring
    · have hm : Measurable (right e w x) :=
        he.meas.mul (hw.meas.comp (measurable_const.prodMk measurable_id))
      refine he.int.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs,right,abs_of_nonneg (mul_nonneg (he.nn y) (hw.nn x y))]
      exact mul_le_of_le_one_right (he.nn _) (hw.le _ _)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [flow,← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [signal,joint_flip,Function.comp_apply,Complex.ofReal_mul]
    ring

end Bulk.Batch

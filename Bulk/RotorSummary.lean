module

public import Bulk.RotorJoint

/-! # The normalized cost after integrating the second set of labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal

variable {X : Type} [MeasureSpace X] {R : X → X → Prop} {d s o : X → ℝ}
    {z : Space} {u n m : ℕ} {p q H A : ℝ} {F : X → ℝ → ℝ} {f g : ℝ → ℝ}
variable {Y : Type} [MeasureSpace Y] [SFinite (volume : Measure Y)]
    {S : Y → Y → Prop} {w : X → Y → ℝ} {e t : Y → ℝ}
    {G : X × Y → ℝ → ℝ} {v : ℕ}

lemma summary_meas (hG : Measurable (Function.uncurry G)) (ht : Measurable t)
    (hw : Cross R w) (he : Weight e) (q : ℝ) :
    Measurable (Function.uncurry (summary G t e w q)) := by
  have hm : Measurable (fun p : (X × ℝ) × Y =>
      right e w p.1.1 p.2 * fiber G t p.1.1 p.2 p.1.2) :=
    ((he.meas.comp measurable_snd).mul
      (hw.meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
      (hG.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        ((measurable_snd.comp measurable_fst).add (ht.comp measurable_snd))))
  have hu : Measurable (fun u : X × ℝ => Batch.total e w u.1) := (hw.total he).comp measurable_fst
  exact Measurable.ite (measurableSet_eq_fun hu measurable_const) measurable_const
    (hm.stronglyMeasurable.integral_prod_right.measurable.div (hu.const_mul q))

omit [SFinite (volume : Measure Y)] in
lemma summary_still (hG : Still (joined R S) G) (hw : Cross R w) (t e : Y → ℝ) (q : ℝ) :
    Still R (summary G t e w q) := by
  intro x x' h
  have h1 : right e w x' = right e w x := funext fun y =>
    congrArg (e y * ·) (hw.still y x x' h)
  have h2 : fiber G t x' = fiber G t x := by
    funext y a
    exact congrFun (hG (x,y) (x',y) (Or.inl ⟨h,rfl⟩)) _
  funext a
  have h3 : Batch.total e w x' = Batch.total e w x := by
    unfold Batch.total;rw [h1]
  by_cases heq : Batch.total e w x = 0
  · rw [summary,summary,ite_eq_left (h3.trans heq),ite_eq_left heq]
  rw [summary,summary,ite_eq_right (show Batch.total e w x' ≠ 0 from fun hn => heq (h3.symm.trans hn)),
    ite_eq_right heq,h1,h2,h3]

lemma summary_bounds (hb : Bounded H G) (ht : Measurable t)
    (hw : Cross R w) (he : Weight e) (hq : 0 < q) :
    Bounded (max 1 (H/q)) (summary G t e w q) := by
  refine ⟨summary_meas hb.meas ht hw he _,?_,?_⟩
  · intro x a
    rw [summary]
    split
    · exact zero_le_one
    exact div_nonneg (curve_nn (right_weight hw he _) (fiber_bounds hb ht _) _)
      (mul_nonneg hq.le (integral_nonneg (right_weight hw he _).nn))
  intro x a
  rw [summary]
  split
  · exact le_max_left _ _
  next hn =>
    have hm : 0 < Batch.total e w x :=
      (integral_nonneg (right_weight hw he _).nn).lt_of_ne (Ne.symm hn)
    refine le_trans ?_ (le_max_right _ _)
    apply (div_le_iff₀ (mul_pos hq hm)).mpr
    rw [← mul_assoc,div_mul_cancel₀ _ hq.ne']
    exact curve_cap (right_weight hw he _) (fiber_bounds hb ht _) _

end Bulk.Roll

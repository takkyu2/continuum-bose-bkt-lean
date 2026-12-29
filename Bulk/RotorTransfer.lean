module

public import Bulk.RotorFiber

/-! # Integrating the first conditional inequality over the other labels -/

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
variable [SFinite (volume : Measure X)]

omit [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)] in
lemma left_int (hf : Family z u R d F) (hd : Weight d) (he : Weight e)
    (hw : Cross R w) (hs : Measurable s) :
    Integrable (fun a : X × Y => joint d e w a * F a.1 (s a.1)) := by
  obtain ⟨H,_,hh⟩ := hf.cap
  exact integrable_product (hw.joint_weight hd he) (s:=fun a => F a.1 (s a.1))
    (hf.meas.comp (measurable_fst.prodMk (hs.comp measurable_fst))) (fun _ => hf.nn _ _)
    (fun _ => hh _ _)

lemma left_pass (hf : Family z u R d F) (hd : Weight d) (he : Weight e)
    (hw : Cross R w) (hs : Measurable s)
    (hl : ∀ y, e y ≠ 0 → Pass z u R (left d w y) s p) :
    p * (∫ a, joint d e w a) ≤ ∫ a : X × Y, joint d e w a * F a.1 (s a.1) := by
  obtain ⟨hi,h₀⟩ := hw.marginal hd he
  have hI := left_int hf hd he hw hs
  rw [← h₀,← integral_const_mul]
  refine le_trans ?_ (integral_prod_symm _ hI).symm.le
  refine integral_mono (hi.const_mul _) hI.integral_prod_right (fun y => ?_)
  simp only [joint_flip,mul_assoc,integral_const_mul]
  by_cases hn : e y = 0
  · simp [hn]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hl y hn _ (hf.left w y)) (he.nn y)

omit [SFinite (volume : Measure X)] in
lemma pay_summary (hf : Family z (u+v) (joined R S) (joint d e w) G)
    (hd : Weight d) (he : Weight e) (hw : Cross R w) (ht : Measurable t)
    (hq : 0 < q) (x : X) (a : ℝ) :
    q * ((∫ y, joint d e w (x,y) * summary G t e w q x a)) ≤
      ∫ y, joint d e w (x,y) * G (x,y) (a+t y) := by
  have h (y : Y) : joint d e w (x,y) = d x * right e w x y := rfl
  simp only [h,mul_assoc,integral_const_mul,integral_mul_const]
  rw [mul_left_comm q]
  apply mul_le_mul_of_nonneg_left _ (hd.nn _)
  change q * (Batch.total e w x * summary G t e w q x a) ≤ curve (right e w x) (fiber G t x) a
  rw [summary,← mul_assoc]
  split
  next hn =>
    rw [hn,mul_zero,zero_mul]
    obtain ⟨H,_,hb⟩ := hf.cap
    exact curve_nn (right_weight hw he x)
      (fiber_bounds (H:=H) ⟨hf.meas,hf.nn,hb⟩ ht x) _
  next hn => exact le_of_eq (mul_div_cancel₀ _ (mul_ne_zero hq.ne' hn))

end Bulk.Roll

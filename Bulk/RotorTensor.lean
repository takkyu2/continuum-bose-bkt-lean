module

public import Bulk.RotorTransfer

/-! # Tensorization under an invariant exclusion constraint -/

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

theorem tensor (hd : Weight d) (he : Weight e) (hw : Cross R w)
    (hs : Measurable s) (ht : Measurable t) (hq : 0 ≤ q)
    (hl : ∀ y, e y ≠ 0 → Pass z u R (left d w y) s p)
    (hr : ∀ x, d x ≠ 0 → Pass z v S (right e w x) t q) :
    Pass z (u+v) (joined R S) (joint d e w) (fun a => s a.1 + t a.2) (p*q) := by
  intro G hG
  have hh := hw.joint_weight hd he
  rcases hq.eq_or_lt with hq|hq
  · rw [← hq,mul_zero,zero_mul]
    exact integral_nonneg fun a => mul_nonneg (hh.nn a) (hG.nn _ _)
  have hF := summary_test hG ht hw he hq hr
  have hI := left_int hF hd he hw hs
  have hJ := hG.int hh (s:=fun a : X × Y => s a.1 + t a.2)
    ((hs.comp measurable_fst).add (ht.comp measurable_snd))
  rw [mul_comm p q,mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (left_pass hF hd he hw hs hl) hq.le) ?_
  refine le_trans (le_of_eq (congrArg (q * ·) (integral_prod _ hI))) ?_
  refine le_trans ?_ (integral_prod _ hJ).symm.le
  rw [← integral_const_mul]
  exact integral_mono (hI.integral_prod_left.const_mul _) hJ.integral_prod_left
    fun x => pay_summary hG hd he hw ht hq x (s x)

end Bulk.Roll

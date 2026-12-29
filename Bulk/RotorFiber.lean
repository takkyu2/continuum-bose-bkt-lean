module

public import Bulk.RotorSummary

/-! # The conditional lower bound after smoothing a normalized cost -/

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

lemma summary_floor (hG : Family z (u+v) (joined R S) (joint d e w) G)
    (ht : Measurable t) (hw : Cross R w) (he : Weight e) (hq : 0 < q)
    {x : X} (hx : d x ≠ 0) (hr : Pass z v S (right e w x) t q) (a : ℝ) :
    1 ≤ fan z u (summary G t e w q x) a := by
  obtain ⟨H,hH,hb⟩ := hG.cap
  have hB : Bounded H G := ⟨hG.meas,hG.nn,hb⟩
  have hh := hr _ (fiber_test hG hH hB ht hx a)
  simp only [add_sub_cancel_right] at hh
  by_cases hv : Batch.total e w x = 0
  · exact fan_floor (fun t => by simp [summary,hv]) _ _ _
  have hm := show 0 < Batch.total e w x from
    (integral_nonneg (right_weight hw he x).nn).lt_of_ne (Ne.symm hv)
  have hs : summary G t e w q x =
      fun r => curve (right e w x) (fiber G t x) r / (q * Batch.total e w x) :=
    funext fun _ => ite_eq_right hv
  rw [hs,fan_div,curve_fan (right_weight hw he x) (fiber_bounds hB ht x),
    le_div_iff₀ (mul_pos hq hm),one_mul]
  exact hh

lemma summary_test (hG : Family z (u+v) (joined R S) (joint d e w) G)
    (ht : Measurable t) (hw : Cross R w) (he : Weight e) (hq : 0 < q)
    (hr : ∀ x, d x ≠ 0 → Pass z v S (right e w x) t q) :
    Family z u R d (summary G t e w q) := by
  obtain ⟨H,hH,hb⟩ := hG.cap
  have hh := summary_bounds (H:=H) ⟨hG.meas,hG.nn,hb⟩ ht hw he hq
  exact ⟨hh.meas,summary_still hG.still hw _ _ _,hh.nn,
    ⟨_,zero_le_one.trans (le_max_left _ _),hh.le⟩,
    fun x hx => summary_floor hG ht hw he hq hx (hr x hx)⟩

omit [SFinite (volume : Measure Y)] [MeasureSpace Y] in
lemma Family.left (hf : Family z u R d F) (w : X → Y → ℝ) (y : Y) :
    Family z u R (Batch.left d w y) F := by
  refine ⟨hf.meas,hf.still,hf.nn,hf.cap,fun x hx => hf.floor x ?_⟩
  exact left_ne_zero_of_mul hx

end Bulk.Roll

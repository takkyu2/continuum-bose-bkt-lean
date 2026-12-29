module

public import Bulk.BatchFactor

/-! # Multiplicative damping in the presence of a cross-exclusion constraint -/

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

theorem Cross.tensor (hw : Cross R w) (hd : Weight d) (he : Weight e)
    (hs : Measurable s) (ht : Measurable t)
    (hg : Measurable (Function.uncurry G)) (hG : ∀ x y, ‖G x y‖ ≤ 1)
    (hr : ∀ y, Still R (fun x => G x y)) (hq : 0 ≤ q)
    (hl : ∀ y, e y ≠ 0 → Damp R (left d w y) s p)
    (hu : ∀ x, d x ≠ 0 → ‖flow (right e w x) t (G x)‖ ≤ q*Batch.total e w x) :
    ‖flow (joint d e w) (fun u => s u.1 + t u.2) (Function.uncurry G)‖ ≤
      p*q*∫ u, joint d e w u := by
  let g (x : X) := normalize (q*Batch.total e w x) (flow (right e w x) t (G x))
  have hp : Probe R g := hw.probe he ht hg hr q
  have hE : flow (joint d e w) (fun u => s u.1 + t u.2) (Function.uncurry G) =
      (q:ℂ) * ∫ y, (e y:ℂ)*flow (left d w y) s g := by
    rw [hw.discharge hd he hs ht hg hG,← hw.transfer hd he hs hp,← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : d x = 0
    · simp [hx]
    have hz : ((q*Batch.total e w x:ℝ):ℂ)*g x = flow (right e w x) t (G x) :=
      normalize_mul (hu x hx)
    rw [Complex.ofReal_mul] at hz
    dsimp only
    rw [← hz]
    ring
  rw [hE,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq]
  exact (mul_le_mul_of_nonneg_left (hw.left_damp hd he hl hp) hq).trans_eq (by ring)

end Bulk.Batch

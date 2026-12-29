module

public import Bulk.PackingBridge

/-! # Confined arms satisfy the unconfined one-point bound -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

open ArmExpansion

lemma arm_bridge (hv : IsRepulsive v) (hh : 0 < h) (hs : 0 < s)
    (hB : 1 ≤ B) (hd : s^2/B ≤ (j+1:ℝ)*h) (ha : ‖z-a‖ ≤ 6*s)
    {O : Finset (Fin n)} {c : Fin n → Trace j}
    (hk : ENNReal.ofReal (heat ((j+1:ℝ)*h) (z-a) / 2) ≤ armKernel v L h m s O c a z) :
    Bridge h B a z (armLaw v L h m s O c a z) := by
  have hn := armKernel_ne_zero hh hk
  refine ⟨?_,fun l φ hφ => ?_⟩
  · filter_upwards [ae_armLaw hv.measurable hn (armKernel_ne_top hh)] with w hw using hw.2
  have h1 : Measurable (armDensity v L h m s O c z) :=
    measurable_armDensity hv.measurable L h m s O measurable_const measurable_const measurable_id
  have h2 : Measurable fun w : Trace j => φ (w l.succ) := hφ.comp (measurable_pi_apply _)
  have h3 : Measurable fun w : Trace j => legKernel (heat h) w fun _ => z :=
    Unfold.measurable_legKernel_heat h measurable_id measurable_const
  let H := heat ((j+1:ℝ)*h) (z-a)
  have hp : 0 < H := by unfold H heat;positivity
  rw [armLaw_of_good hn (armKernel_ne_top hh),lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ h1 h2]
  refine le_trans (mul_le_mul' (inv_le_of_half_le hp hk)
    (lintegral_mono fun w => mul_le_mul' (armDensity_le v L hh.le m s O c z w) le_rfl)) ?_
  have hf : Measurable (fun w : Trace j => legKernel (heat h) w (fun _ => z) * φ (w l.succ)) := h3.mul h2
  rw [Unfold.lintegral_startLegs a j hf]
  simp only [Fin.cons_succ]
  rw [DefectBound.lintegral_leg_mul hh z hφ j l a,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← mul_assoc,← mul_assoc (ENNReal.ofReal (boost B))]
  refine mul_le_mul' ?_ le_rfl
  have ht := Unfold.heat_nonneg (from_pos hh l).1 (y-a)
  unfold fromStart at ht
  have hb := boost_pos B
  rw [← ENNReal.ofReal_mul ht,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hb.le]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_left (bridge_heat hh hs hB hd ha l y)
    (show 0 ≤ 2/H by positivity)).trans_eq ?_
  change 2/H * (8 * Real.exp (9*B) * H * _) = _
  unfold boost
  field_simp
  <;>ring

end Bulk.Packing

module

public import Bulk.SpreadSeed

/-! # One smoothing preserves the total strength and makes a plateau -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spread

open MeasureTheory Finset Classical Metric
open scoped ENNReal
open FieldBound Local

variable {n m : ℕ} {A L r d M : ℝ} {v : Space → ℝ≥0∞}

variable {φ : Space → ℝ}

lemma Seed.outside (h : Seed φ A r M) (hr : 0 < r) {x : Space} (hx : 4*r ≤ ‖x‖) :
    smooth r φ x = 0 := by
  have he : ∀ z ∈ ball (0:Space) (2*r), φ (x+z) = 0 := by
    intro z hz
    rw [mem_ball,dist_zero_right] at hz
    refine h.support _ ?_
    have hn := norm_sub_le (x+z) z
    rw [add_sub_cancel_right] at hn
    linarith
  unfold smooth avg
  rw [setIntegral_congr_fun measurableSet_ball (g := fun _ => 0) he]
  simp

lemma Seed.preserve (h : Seed φ A r M) (hr : 0 < r) :
    (∫ x, smooth r φ x) = M := by
  have : IsFiniteMeasure (volume.restrict (ball (0:Space) (2*r))) := finite_ball _
  have : IsFiniteMeasure (volume.restrict (ball (0:Space) (4*r))) := finite_ball _
  have hi : Integrable (Function.uncurry fun (x z : Space) => φ (x+z))
      ((volume.restrict (ball (0:Space) (4*r))).prod (volume.restrict (ball (0:Space) (2*r)))) :=
    Integrable.of_bound (h.meas.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
      A (.of_forall fun p => by rw [Real.norm_eq_abs]; exact h.bdd _)
  have he (z : Space) (hz : z ∈ ball (0:Space) (2*r)) :
      (∫ x in ball (0:Space) (4*r), φ (x+z)) = M := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,integral_add_right_eq_self,h.mass]
    intro x hx
    rw [mem_ball,dist_zero_right] at hz
    rw [mem_ball,dist_zero_right,not_lt] at hx
    have hn := norm_sub_le (x+z) z
    rw [add_sub_cancel_right] at hn
    exact h.support _ (by linarith)
  have hs : ∀ x ∉ ball (0:Space) (4*r), smooth r φ x = 0 := by
    intro x hx
    rw [mem_ball,dist_zero_right,not_lt] at hx
    exact h.outside hr hx
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  simp only [smooth,avg,integral_div,integral_integral_swap hi]
  rw [setIntegral_congr_fun measurableSet_ball (g := fun _ => M) he,
    setIntegral_const, smul_eq_mul,div_eq_iff (vol_pos (by positivity : 0 < 2*r)).ne',mul_comm]
  rfl

lemma Seed.next (h : Seed φ A r M) (hr : 0 < r) : Seed (smooth r φ) (A/64) (4*r) M := by
  refine ⟨avg_meas _ (h.meas.comp (measurable_fst.add measurable_snd)),fun x =>
    avg_nonneg hr (fun _ => h.nn _),h.peak hr,fun x hx => h.outside hr hx.le,h.preserve hr,?_⟩
  refine h.small.trans_eq ?_
  rw [vol_eq hr.le,vol_eq (by positivity : 0 ≤ 4*r)]
  ring

end Bulk.Spread

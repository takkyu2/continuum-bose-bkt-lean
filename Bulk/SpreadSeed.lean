module

public import Bulk.LocalSpatial

/-! # A finite range test below one pair interaction -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spread

open MeasureTheory Finset Classical Metric
open scoped ENNReal
open FieldBound Local

variable {n m : ℕ} {A L r d M : ℝ} {v : Space → ℝ≥0∞}

def vol (r : ℝ) := volume.real (ball (0:Space) r)

lemma vol_pos (hr : 0 < r) : 0 < vol r :=
  ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr hr)).ne'
    measure_ball_lt_top.ne

lemma vol_eq (hr : 0 ≤ r) : vol r = r^3 * vol 1 := by
  simp only [vol, Measure.real]
  rw [Measure.addHaar_ball volume 0 hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [Space]

lemma finite_ball (r : ℝ) : IsFiniteMeasure (volume.restrict (ball (0:Space) r)) :=
  ⟨by rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩

def avg (r : ℝ) (g : Space → ℝ) :=
  (∫ z in ball (0:Space) (2*r), g z) / vol (2*r)

lemma avg_nonneg (hr : 0 < r) {g : Space → ℝ} (h : ∀ z, 0 ≤ g z) :
    0 ≤ avg r g := div_nonneg (integral_nonneg h) (vol_pos (by positivity)).le

lemma avg_meas (r : ℝ) {α : Type} [MeasurableSpace α] {g : α → Space → ℝ}
    (hg : Measurable (Function.uncurry g)) : Measurable fun x => avg r (g x) := by
  exact (hg.stronglyMeasurable.integral_prod_right.measurable).div_const _

structure Seed (φ : Space → ℝ) (A r M : ℝ) : Prop where
  meas : Measurable φ
  nn : ∀ x, 0 ≤ φ x
  cap : ∀ x, φ x ≤ A
  support : ∀ x, r < ‖x‖ → φ x = 0
  mass : (∫ x, φ x) = M
  small : 8*M ≤ vol r * A

variable {φ : Space → ℝ}

lemma Seed.bdd (h : Seed φ A r M) (x : Space) : |φ x| ≤ A := by
  rw [abs_of_nonneg (h.nn x)]; exact h.cap _

lemma Seed.int (h : Seed φ A r M) : Integrable φ := by
  have : IsFiniteMeasure (volume.restrict (ball (0:Space) (r+1))) := finite_ball _
  have hi : IntegrableOn φ (ball (0:Space) (r+1)) :=
    Integrable.of_bound h.meas.aestronglyMeasurable A
      (.of_forall fun x => by rw [Real.norm_eq_abs];exact h.bdd _)
  exact (integrable_indicator_iff measurableSet_ball).mpr hi |>.congr (.of_forall fun x => by
    by_cases hx : x ∈ ball (0:Space) (r+1)
    · exact Set.indicator_of_mem hx _
    rw [Set.indicator_of_notMem hx, h.support]
    rw [mem_ball,dist_zero_right,not_lt] at hx
    linarith)

def smooth (r : ℝ) (φ : Space → ℝ) (x : Space) := avg r fun z => φ (x+z)

lemma Seed.peak (h : Seed φ A r M) (hr : 0 < r) (x : Space) :
    smooth r φ x ≤ A / 64 := by
  have h1 : (∫ z in ball (0:Space) (2*r), φ (x+z)) ≤ M :=
    (setIntegral_le_integral (h.int.comp_add_left x)
      (.of_forall (fun z => h.nn _))).trans_eq ((integral_add_left_eq_self φ x).trans h.mass)
  have h2 := h.small
  rw [smooth,avg,div_le_iff₀ (vol_pos (by positivity)),vol_eq (by positivity : 0 ≤ 2*r)]
  rw [vol_eq hr.le] at h2
  linarith

lemma Seed.plateau (h : Seed φ A r M) (hr : 0 < r) {x : Space} (hx : ‖x‖ < r) :
    smooth r φ x = M / vol (2*r) := by
  unfold smooth avg
  congr 1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_add_left_eq_self, h.mass]
  intro z hz
  rw [mem_ball,dist_zero_right,not_lt] at hz
  exact h.support _ (by linarith [norm_add_le (-x) (x+z),
    show ‖-x + (x+z)‖ = ‖z‖ by rw [neg_add_cancel_left], norm_neg x])

end Bulk.Spread

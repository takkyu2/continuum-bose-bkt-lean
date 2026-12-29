-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the high-density unit disk project on Lean 4.36.0.
module

public import Gas.Disk

/-!
# Area of the disk in a periodic cell

The shortest representative and area estimates are adapted respectively
from InsertionPeriodic and ContactBoundTube by Dave Goel.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Disk

theorem torusNorm_le (L : ℝ) (z : Plane) (u : Fin 2 → ℤ) : torusNorm L z ≤ ‖z + period L u‖ :=
  ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ u

theorem period_apply (L : ℝ) (u : Fin 2 → ℤ) (i : Fin 2) : period L u i = L * u i := rfl

/-- The shortest distance on the torus is attained. -/
theorem exists_torusNorm_eq {L : ℝ} (hL : 0 < L) (z : Plane) :
    ∃ u, torusNorm L z = ‖z + period L u‖ := by
  refine ⟨-fun i => round (z i / L), le_antisymm (torusNorm_le L z _) (le_ciInf fun u => ?_)⟩
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := round_le (z i / L) (-u i)
  have h1 : ∀ n : ℤ, |z i / L - n| * L = |z i - L * n| := fun n => by
    rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
    congr 1
    field_simp
  have h2 := mul_le_mul_of_nonneg_right h hL.le
  rw [h1, h1] at h2
  simp only [PiLp.add_apply, period_apply, Pi.neg_apply, Real.norm_eq_abs]
  push_cast at h2 ⊢
  rw [mul_neg, ← sub_eq_add_neg]
  rw [mul_neg, sub_neg_eq_add] at h2
  exact pow_le_pow_left₀ (abs_nonneg _) h2 2

/-- The points within the distance one of `c` on the torus. -/
def unitDisk (L : ℝ) (c : Plane) : Set Plane := {y | torusNorm L (y - c) ≤ 1}

theorem measurableSet_unitDisk (L : ℝ) (c : Plane) : MeasurableSet (unitDisk L c) :=
  measurableSet_le ((measurable_torusNorm L).comp (measurable_id.sub_const c))
    measurable_const

theorem measurable_indicator_unitDisk (L : ℝ) (c : Plane) :
    Measurable ((unitDisk L c).indicator (1 : Plane → ℝ≥0∞)) :=
  measurable_one.indicator (measurableSet_unitDisk L c)

/-- The area of the disk on the torus. -/
theorem lintegral_cell_unitDisk_le {L : ℝ} (hL : 0 < L) (c : Plane) :
    ∫⁻ x in cell L, (unitDisk L c).indicator 1 x ≤ ENNReal.ofReal Real.pi := by
  have hm : Measurable ((Metric.closedBall c 1).indicator (1 : Plane → ℝ≥0∞)) :=
    measurable_one.indicator Metric.isClosed_closedBall.measurableSet
  calc ∫⁻ x in cell L, (unitDisk L c).indicator 1 x
      ≤ ∫⁻ x in cell L, ∑' u : Fin 2 → ℤ,
          (Metric.closedBall c 1).indicator (1 : Plane → ℝ≥0∞) (x + period L u) := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ unitDisk L c
        · obtain ⟨u, hu⟩ := exists_torusNorm_eq hL (x - c)
          refine le_trans ?_ (ENNReal.le_tsum u)
          have hx' : x + period L u ∈ Metric.closedBall c 1 := by
            rw [mem_closedBall_iff_norm, add_sub_right_comm, ← hu]
            exact hx
          rw [indicator_of_mem hx, indicator_of_mem hx']
          rfl
        · rw [indicator_of_notMem hx]
          exact zero_le
    _ = ∫⁻ x, (Metric.closedBall c 1).indicator (1 : Plane → ℝ≥0∞) x := by
        have hmu : ∀ u : Fin 2 → ℤ, Measurable fun x : Plane =>
            (Metric.closedBall c 1).indicator (1 : Plane → ℝ≥0∞) (x + period L u) := fun u =>
          hm.comp (measurable_add_const _)
        rw [lintegral_tsum fun u => (hmu u).aemeasurable, ← LoopBounds.lintegral_eq_tsum_cell hL]
    _ = ENNReal.ofReal Real.pi := by
        rw [lintegral_indicator_one Metric.isClosed_closedBall.measurableSet,
          EuclideanSpace.volume_closedBall_fin_two]
        simp

end BoseGas2D.Gas.Disk

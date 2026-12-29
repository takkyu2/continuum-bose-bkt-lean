-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.Profile

/-!
# Area of the disk in a periodic cell

The shortest representative and area estimates are adapted respectively
from InsertionPeriodic and ContactBoundTube by Dave Goel.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Bulk.Soft

theorem torusNorm_le (L : ℝ) (z : Space) (u : Fin 3 → ℤ) : torusNorm L z ≤ ‖z + period L u‖ :=
  ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ u

theorem period_apply (L : ℝ) (u : Fin 3 → ℤ) (i : Fin 3) : period L u i = L * u i := rfl

/-- The shortest distance on the torus is attained. -/
theorem exists_torusNorm_eq {L : ℝ} (hL : 0 < L) (z : Space) :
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

end Bulk.Soft

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module
public import Bulk.Theta

public import Bulk.LowDefs
import Bulk.IdealRegionPeierls
import Bulk.IdealRegionCutoff

/-!
# The ideal gas in a region, and smooth cutoffs adapted to boxes
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk

/-- **The ideal Bose gas in a region** at the fugacity `1/e`. -/
theorem exists_ideal_region_bound : ∃ C : ℝ, 0 < C ∧ ∀ (L t : ℝ) (D : Set Space), 0 < L → 0 < t →
    MeasurableSet D → (∀ x (u : Fin 3 → ℤ), x + period L u ∈ D ↔ x ∈ D) → ∀ n : ℕ,
      ∑ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-i)) * boseRegion L i D 0 t ≤
        ENNReal.ofReal (Real.exp (C * (volume (D ∩ cell L)).toReal * (heatPrice t L))) :=
  ⟨4, by norm_num, fun _ _ _ hL ht hD _ n => IdealRegion.ideal_region_aux hL ht hD n⟩

/-- **Cutoffs.** A smooth function that is one on a set of boxes and zero away from its neighbours, with
a gradient of the order of the inverse side of a box. -/
theorem exists_box_cutoff : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (k : ℕ) [NeZero k]
    (B : Finset (Fin 3 → ZMod k)), 0 < L → ∃ θ : Space → ℝ, ContDiff ℝ 1 θ ∧
      (∀ x (u : Fin 3 → ℤ), θ (x + period L u) = θ x) ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
      (∀ x, boxOf L k x ∈ B → θ x = 1) ∧ (∀ x, boxOf L k x ∉ boxNear 2 B → θ x = 0) ∧
      ∀ x, ‖fderiv ℝ θ x‖ ≤ C * k / L :=
  IdealRegion.exists_box_cutoff_aux

end Bulk

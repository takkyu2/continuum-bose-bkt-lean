-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.ArmDefs
public import Bulk.FreePathsLong

/-!
# Long free paths are rare

The bounds hold on every time grid, with constants that do not depend on the mesh.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk

/-- Paths of diameter larger than `D √δ`, `δ = r h`. -/
theorem exists_isRareTest_long : ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (L h D : ℝ) (r : ℕ), 0 < L → 0 < h → 0 ≤ D →
    1 ≤ r → IsRareTest L h (κ * D ^ 2 - C) {l : Fin (r + 1) → Space | IsLong (D * √(r * h)) l} :=
  ⟨144⁻¹, 4, by norm_num, by norm_num, fun _ _ _ _ _ hh hD hr => FreePaths.isRareTest_long hh hD hr⟩

end Bulk

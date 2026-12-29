-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Gas.Contract
public import Bulk.Cubic
public import Bulk.Model

/-! # Probing a current with an arbitrary real edge field -/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate


namespace Bulk.Phase

open Bulk.Cubic Currents

variable {n M : ℕ} [NeZero n]

/-- Angles in this section are measured in turns. -/
def step (z : Space) (e : Edge n) : ℝ :=
  match e.2 with
  | .east => z 0 / n
  | .north | .along => z 1 / n
  | .up => z 2 / n

def flux (z : Space) (X : Edge n → ℤ) : ℝ := ∑ e, step z e * X e

def lineSum (z : Edge n → ℝ) (X : Edge n → ℤ) : ℝ := ∑ e, z e * X e

end Bulk.Phase

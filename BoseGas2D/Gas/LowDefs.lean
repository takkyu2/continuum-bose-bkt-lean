-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the high-density unit disk project on Lean 4.36.0.
module

public import BoseGas2D.Gas.Trial
public import Gas.Disk

/-!
# The low-temperature regime: common notation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- A freely chosen upper temperature. This parameter appears only
in intermediate estimates, never in a potential or observable. -/
class ThermalWindow where
  upper : ℝ

variable [ThermalWindow]

/-- Temperature-independent during the whole proof on the indicated interval. -/
def energyUnit : ℝ := 256 * max 1 ThermalWindow.upper

def energyScale (_ρ : ℝ) : ℝ := energyUnit

theorem energyUnit_ge : 256 ≤ energyUnit := by
  unfold energyUnit
  linarith [le_max_left 1 ThermalWindow.upper]

theorem energyUnit_pos : 0 < energyUnit := by linarith [energyUnit_ge]

theorem side_one {x : ℝ} (h : energyUnit ≤ x * energyUnit) : 1 ≤ x := by
  exact le_of_mul_le_mul_right (by simpa using h) energyUnit_pos

theorem side_large {x : ℝ} (h : 256 * energyUnit ≤ x * energyUnit) : 256 ≤ x :=
  le_of_mul_le_mul_right h energyUnit_pos

theorem side_small {x K : ℝ} (hx : 0 ≤ x) (h : x * energyUnit ≤ 4 * K) : 256 * x ≤ 4 * K := by
  linarith [mul_le_mul_of_nonneg_right energyUnit_ge hx]

/-- All positive temperatures below the chosen ceiling, uniformly in the density. -/
def IsLow (_ρ T : ℝ) : Prop := 0 < T ∧ 256 * T ≤ energyUnit

theorem low_of_le {ρ T : ℝ} (hT : 0 < T) (ht : T ≤ ThermalWindow.upper) : IsLow ρ T :=
  ⟨hT, mul_le_mul_of_nonneg_left (ht.trans (le_max_right _ _)) (by norm_num)⟩

/-- The partition function `Z_n[W]` of `n` particles with the interaction truncated at height `m` and
the additional potential `-W`. -/
def fieldTrace (v : ℝ → ℝ≥0∞) (L T : ℝ) (m n : ℕ) (W : (Fin n → Plane) → ℝ) : ℝ :=
  boseTrace L n (fun X => energy v L m X - W X) (1 / T)

/-- The number of particles that share their box with another particle. -/
def crowded (L : ℝ) (k : ℕ) {n : ℕ} (X : Fin n → Plane) : ℕ :=
  (Finset.univ.filter fun i => ∃ i', i' ≠ i ∧ boxOf L k (X i') = boxOf L k (X i)).card

/-- The points in the central two thirds of their box, in each direction. -/
def boxCore (L : ℝ) (k : ℕ) : Set Plane :=
  {x | ∀ i, Int.fract (x i * k / L) ∈ Icc (1 / 6 : ℝ) (5 / 6)}

open Classical in
/-- The number of particles in the central parts of a set of boxes. -/
def coreCount (L : ℝ) (k : ℕ) (B : Finset (Fin 2 → ZMod k)) {n : ℕ} (X : Fin n → Plane) : ℕ :=
  (Finset.univ.filter fun i => boxOf L k (X i) ∈ B ∧ X i ∈ boxCore L k).card

open Classical in
/-- The number of particles in a set of boxes that have another particle within the distance `r`. -/
def nearCount (L r : ℝ) (k : ℕ) (B : Finset (Fin 2 → ZMod k)) {n : ℕ} (X : Fin n → Plane) : ℕ :=
  (Finset.univ.filter fun i => boxOf L k (X i) ∈ B ∧
    ∃ i', i' ≠ i ∧ torusNorm L (X i - X i') ≤ r).card

end BoseGas2D.Gas

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.Trial
public import Bulk.Profile
public import Bulk.Theta

/-!
# The low-temperature regime: common notation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk

/-- A freely chosen upper temperature. This parameter appears only
in intermediate estimates, never in a potential or observable. -/
class ThermalWindow where
  upper : ℝ

variable [ThermalWindow]

/-- Temperature-independent during the whole proof on the indicated interval. -/
def energyUnit : ℝ := 256 * (max 1 ThermalWindow.upper) ^ 2

def energyScale (_ρ : ℝ) : ℝ := energyUnit

theorem energyUnit_ge : 256 ≤ energyUnit := by
  unfold energyUnit
  nlinarith [le_max_left 1 ThermalWindow.upper]

theorem energyUnit_pos : 0 < energyUnit := by linarith [energyUnit_ge]

theorem side_one {x : ℝ} (h : energyUnit ≤ x * energyUnit) : 1 ≤ x := by
  exact le_of_mul_le_mul_right (by simpa using h) energyUnit_pos

theorem side_large {x : ℝ} (h : 256 * energyUnit ≤ x * energyUnit) : 256 ≤ x :=
  le_of_mul_le_mul_right h energyUnit_pos

theorem side_small {x K : ℝ} (hx : 0 ≤ x) (h : x * energyUnit ≤ 4 * K) : 256 * x ≤ 4 * K := by
  linarith [mul_le_mul_of_nonneg_right energyUnit_ge hx]

/-- All positive temperatures below the chosen ceiling, uniformly in the density. -/
def IsLow (_ρ T : ℝ) : Prop := 0 < T ∧ 256 * T ≤ energyUnit ∧ thermal (2*T) ≤ energyUnit

theorem low_of_le {ρ T : ℝ} (hT : 0 < T) (ht : T ≤ ThermalWindow.upper) : IsLow ρ T := by
  have h1 := le_max_left (1:ℝ) ThermalWindow.upper
  have h2 := ht.trans (le_max_right 1 ThermalWindow.upper)
  refine ⟨hT,by unfold energyUnit; nlinarith,?_⟩
  let a := max 1 ThermalWindow.upper
  have h3 : 1 ≤ 2*a := by unfold a; linarith
  calc
    thermal (2*T) ≤ (2*a) ^ (3/2:ℝ) :=
      Real.rpow_le_rpow (by positivity) (by unfold a; linarith) (by norm_num)
    _ ≤ (2*a) ^ (2:ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h3 (by norm_num)
    _ ≤ energyUnit := by unfold energyUnit a; nlinarith [sq_nonneg (max 1 ThermalWindow.upper)]

lemma cube_one {x : ℝ} (hx : 0 ≤ x) (h : 1 ≤ x^2) : 1 ≤ x^3 :=
  one_le_pow₀ (by nlinarith : 1 ≤ x)

lemma heatPrice_le {L T u : ℝ} (hL : 1 ≤ L) (hT : 0 < T) (hu : 1 ≤ u)
    (hh : thermal (2*T) ≤ u) {t : ℝ} (ht : 0 < t) (htT : 1/t ≤ 2*T) :
    heatPrice t L ≤ 2*u := by
  have h3 : (1:ℝ) ≤ L^3 := one_le_pow₀ hL
  rw [heatPrice,two_mul]
  exact add_le_add ((Real.rpow_le_rpow (by positivity) htT (by norm_num : (0:ℝ) ≤ 3/2)).trans hh)
    ((one_div_le_one_div_of_le one_pos h3).trans (by simpa))

/-- The partition function `Z_n[W]` of `n` particles with the interaction truncated at height `m` and
the additional potential `-W`. -/
def fieldTrace (v : Space → ℝ≥0∞) (L T : ℝ) (m n : ℕ) (W : (Fin n → Space) → ℝ) : ℝ :=
  boseTrace L n (fun X => energy v L m X - W X) (1 / T)

/-- The number of particles that share their box with another particle. -/
def crowded (L : ℝ) (k : ℕ) {n : ℕ} (X : Fin n → Space) : ℕ :=
  (Finset.univ.filter fun i => ∃ i', i' ≠ i ∧ boxOf L k (X i') = boxOf L k (X i)).card

/-- The points in the central two thirds of their box, in each direction. -/
def boxCore (L : ℝ) (k : ℕ) : Set Space :=
  {x | ∀ i, Int.fract (x i * k / L) ∈ Icc (1 / 6 : ℝ) (5 / 6)}

open Classical in
/-- The number of particles in the central parts of a set of boxes. -/
def coreCount (L : ℝ) (k : ℕ) (B : Finset (Fin 3 → ZMod k)) {n : ℕ} (X : Fin n → Space) : ℕ :=
  (Finset.univ.filter fun i => boxOf L k (X i) ∈ B ∧ X i ∈ boxCore L k).card

open Classical in
/-- The number of particles in a set of boxes that have another particle within the distance `r`. -/
def nearCount (L r : ℝ) (k : ℕ) (B : Finset (Fin 3 → ZMod k)) {n : ℕ} (X : Fin n → Space) : ℕ :=
  (Finset.univ.filter fun i => boxOf L k (X i) ∈ B ∧
    ∃ i', i' ≠ i ∧ torusNorm L (X i - X i') ≤ r).card

end Bulk

module

public import Bulk.LocalWindow
public import Bulk.LowDefs
public import Bulk.RareArmsBoxes

/-! # A short-distance condition chosen uniformly over all shapes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal


open RareArms

def unit (Θ : ℝ) := @energyUnit ⟨Θ⟩

theorem unit_pos (Θ : ℝ) : 0 < unit Θ := @energyUnit_pos ⟨Θ⟩

theorem unit_ge (Θ : ℝ) : 1 ≤ unit Θ := by
  unfold unit
  linarith [@energyUnit_ge ⟨Θ⟩]

def heatCoeff (Θ : ℝ) : ℝ :=
  Classical.choose (exists_pheat_box_le (unit Θ) (unit_ge Θ) one_le_two)

def fieldCap (Θ : ℝ) : ℝ :=
  max 1 (640 * heatCoeff Θ * lineSum ^ 3)

theorem cap_ge (Θ : ℝ) : 1 ≤ fieldCap Θ := le_max_left _ _

def target (Θ : ℝ) : ℝ := 256 + 2*(fieldCap Θ + 3)

theorem target_ge (Θ : ℝ) : 256 ≤ target Θ := by
  unfold target
  linarith [cap_ge Θ]

def radius (Θ : ℝ) : ℝ := 1 / √(16 * target Θ * unit Θ)

theorem radius_pos (Θ : ℝ) : 0 < radius Θ := by
  have hu := unit_pos Θ
  have ht : 0 < target Θ := by linarith [target_ge Θ]
  unfold radius
  positivity

theorem radius_bound (Θ q : ℝ) (hq : q ≤ target Θ) :
    16 * q * unit Θ * (radius Θ)^2 ≤ 1 := by
  have hu := unit_pos Θ
  have ht : 0 < target Θ := by linarith [target_ge Θ]
  rw [radius, div_pow, one_pow, Real.sq_sqrt (by positivity), mul_one_div]
  exact (div_le_one (by positivity)).mpr (by gcongr)

def near (w : Space → ℝ≥0∞) (Θ : ℝ) : Prop :=
  0 < volume {x : Space | ‖x‖ < radius Θ ∧ 0 < w x}

theorem at_origin {w : Space → ℝ≥0∞} (h : frequent w) (Θ : ℝ) : near w Θ :=
  h _ (radius_pos Θ)

/-- Only a condition on the support of the profile, with a radius fixed by the temperature ceiling. -/
class Access [Profile] [ThermalWindow] : Prop where
  supported : near Profile.shape ThermalWindow.upper

end Bulk.Local

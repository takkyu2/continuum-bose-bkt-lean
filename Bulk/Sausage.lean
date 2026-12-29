-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.Model
public import Bulk.SausageHeat
public import Bulk.SausageWalk

/-! # The free walk marginal -/
public section
open MeasureTheory
namespace Bulk.Sausage

variable (ν : Measure Space) [IsProbabilityMeasure ν] {τ : ℝ}

/-- After `k + 1` steps the position has the density `heat ((k + 1) τ)`. -/
theorem map_walkPos_heat (hν : ν = heatLaw τ) (hτ : 0 < τ) (k : ℕ) :
    (walkLaw ν).map (fun ω => walkPos ω (k + 1)) = heatLaw ((k + 1 : ℕ) * τ) := by
  induction k with
  | zero =>
    have h : (fun ω : ℕ → Space => walkPos ω (0 + 1)) = fun ω => ω 0 := by
      funext ω; simp [walkPos]
    rw [h]
    refine (Measure.infinitePi_map_eval (fun _ : ℕ => ν) 0).trans ?_
    rw [hν]; simp
  | succ k ih =>
    rw [map_walkPos_succ, ih, hν, heatLaw_conv_heatLaw (by positivity) hτ]
    congr 1
    push_cast
    ring

end Bulk.Sausage

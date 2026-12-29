-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.LowDefs
public import Bulk.GasLimit

/-!
# The law of the paths on the time grid

A configuration `w` gives for every particle the positions `w i 0, …, w i j` at the grid times of one
period. The first one lies in the cell, the others follow in the covering space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

open BoseGas2D.Gas

namespace Bulk

/-- The configurations of `n` legs with `j + 1` positions. -/
abbrev Legs (n j : ℕ) : Type := Fin n → Fin (j + 1) → Space

/-- The weight of a configuration, summed over the permutations and the windings that close the
legs to loops. -/
def legsWeight (v : Space → ℝ≥0∞) (L T : ℝ) (m : ℕ) {n j : ℕ} (w : Legs n j) : ℝ≥0∞ :=
  (∑ π : Equiv.Perm (Fin n), links (fun w w' => ∑' u, liftKernel L (1 / T / (j + 1)) u w w') π w) *
    ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L (1 / T / (j + 1)) m) w))

/-- The mean of `F` in the canonical law of the paths. -/
def gridMean (v : Space → ℝ≥0∞) (L T : ℝ) (m : ℕ) {n j : ℕ} (F : Legs n j → ℝ≥0∞) : ℝ≥0∞ :=
  ((n ! : ℝ≥0∞) * gridPart v L T m j n)⁻¹ *
    ∫⁻ w, legsWeight v L T m w * F w ∂Measure.pi fun _ => planeLegs L j

/-- Functions of the legs that do not change when positions are shifted by lattice vectors, the same
vector for all times of one leg. -/
def IsLegPeriodic (L : ℝ) {n j : ℕ} (F : Legs n j → ℝ≥0∞) : Prop :=
  ∀ (w : Legs n j) (u : Fin n → Fin 3 → ℤ), F (fun i k => w i k + period L (u i)) = F w

/-- The integral over the paths of `r` steps of length `h` from `x` to `x'`, with an additional free
time `σ₁` at the beginning and `σ₂` at the end, of a function `f` of the `r + 1` positions between. -/
def bridgeIntegral (h σ₁ σ₂ : ℝ) (r : ℕ) (f : (Fin (r + 1) → Space) → ℝ≥0∞) (x x' : Space) : ℝ≥0∞ :=
  ∫⁻ w : Fin (r + 1) → Space, ENNReal.ofReal (heat σ₁ (w 0 - x)) *
    (∏ k : Fin r, ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) *
      ENNReal.ofReal (heat σ₂ (x' - w (Fin.last r))) * f w

end Bulk

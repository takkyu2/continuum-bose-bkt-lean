-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.ArmsCut
public import Bulk.PieceDefs
public import Bulk.Marks

/-!
# Marked legs that survive against a frozen environment: definitions
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace Bulk

open Bulk.Cubic (Vertex)

/-- The scales of the construction: cells of side `s` on the torus of side `N s`, arms with `j' + 1`
steps of length `h` and total time `δ ≈ s²/B`, an interaction of range at most `s`, and a small mean
defect `η` for two confined free arms with separated starts and ends. In the bounded profile case one also has a pointwise bound. -/
structure ArmScale (pointwise : Bool) (v : Space → ℝ≥0∞) (N : ℕ) (s h r₀ B ε η : ℝ) (m j' : ℕ) : Prop where
  cells : 100 ≤ N
  side : 0 < s
  step : 0 < h
  guard : 0 < r₀
  guard_le : r₀ ≤ ε * s
  time_lower : s ^ 2 / B ≤ (j' + 1) * h
  time_upper : (j' + 1) * h ≤ 2 * s ^ 2 / B
  range : ∀ z, s < torusNorm (N*s) z → pairValue v (N*s) z = 0
  uniform : pointwise = true → ∀ w w' : Fin (j' + 1) → Space,
    1 - Real.exp (-legEnergy v (N * s) h m w w') ≤ η
  defect : ∀ a a' z z' : Space, ‖z - a‖ ≤ 6 * s → ‖z' - a'‖ ≤ 6 * s →
    r₀ < torusNorm (N * s) (a - a') → r₀ < torusNorm (N * s) (z - z') →
      armIntegral h a z (fun w : Fin (j' + 1) → Space => armIntegral h a' z' fun w' =>
        {w' | Confined (10 * s) w ∧ Confined (10 * s) w'}.indicator (fun w' =>
          ENNReal.ofReal (1 - Real.exp (-legEnergy v (N * s) h m w w'))) w') ≤
        ENNReal.ofReal (η * (heat ((j' + 1) * h) (z - a) * heat ((j' + 1) * h) (z' - a')))

abbrev IsArmScale := ArmScale true

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
/-- At most `K` marked legs begin or end near the leg `i`. -/
def IsCapped (L s : ℝ) (K : ℕ) (A b : ι → Space) (σ : Finset ι) (i : ι) : Prop :=
  (σ.filter fun i' => torusNorm L (A i - A i') ≤ 50 * s).card ≤ K ∧
    (σ.filter fun i' => torusNorm L (b i - b i') ≤ 50 * s).card ≤ K

open Classical in
/-- The marked legs of the vertex `x` that are strongly good and not crowded by other marked legs. -/
def strongMarked (v : Space → ℝ≥0∞) (N : ℕ) (s h r₀ ν : ℝ) (m K : ℕ) {j' : ℕ} (P Q : ι → Fin (j' + 1) → Space)
    (b : ι → Space) (σ : Finset ι) (x : Vertex N) : Finset ι :=
  σ.filter fun i => boxOf (N * s) N (P i 0) = vertexBox x ∧
    IsStrong v (N * s) h m s r₀ ν P Q b i ∧ IsCapped (N * s) s K (fun i => P i 0) b σ i

open Classical in
/-- The bound for the weight of the configurations in which all vertices in `V` are flagged. A vertex
is flagged if it has too few strongly good marked legs, or with a small conditional probability `q₁`. -/
def flagBound (v : Space → ℝ≥0∞) (N : ℕ) (s h r₀ ν α q₁ : ℝ) (m K M₁ : ℕ) {j' : ℕ}
    (V : Finset (Vertex N)) (P Q : ι → Fin (j' + 1) → Space) (b : ι → Space) : ℝ≥0∞ :=
  ∑ σ : Finset ι, ENNReal.ofReal (markWeight α σ) * ∑ V' ∈ V.powerset,
    if ∀ x ∈ V', (strongMarked v N s h r₀ ν m K P Q b σ x).card < 8 * M₁ + 1 then
      ENNReal.ofReal (q₁ ^ (V.card - V'.card)) else 0

/-- The density of the middle points at the anchors `A` and `b`. -/
def cutDensity (v : Space → ℝ≥0∞) (L h : ℝ) (m j' : ℕ) {n : ℕ} (A b y : Fin n → Space) : ℝ≥0∞ :=
  ENNReal.ofReal (gridKernel (energy v L m) h j' A y) * ENNReal.ofReal (gridKernel (energy v L m) h j' y b)

end Bulk

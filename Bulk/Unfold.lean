-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.Legs
public import Bulk.Trotter
import Bulk.UnfoldGrid
import Bulk.UnfoldFold
import Bulk.UnfoldChain

/-!
# Kernels on the time grid as a gas of loops

The traces of the kernels on the time grid are integrals over legs, and legs in the covering space can be
folded to the torus.
-/

public section

open MeasureTheory Set
open scoped ENNReal

open BoseGas2D.Gas

namespace Bulk

/-- A trace of the kernel on the time grid, with end points shifted by lattice vectors. -/
theorem lintegral_gridKernel_eq {v : Space → ℝ≥0∞} (hv : Measurable v) {L h : ℝ} (hL : 0 < L)
    (hh : 0 < h) (m j n : ℕ) (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) :
    ∫⁻ X in {X : Fin n → Space | ∀ i, X i ∈ cell L},
        ENNReal.ofReal (gridKernel (energy v L m) h j X fun i => X (π i) + period L (u i)) =
      ∫⁻ w : Fin n → Fin (j + 1) → Space, (∏ i, liftKernel L h (u i) (w i) (w (π i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w))
          ∂(Measure.pi fun _ => planeLegs L j) :=
  Unfold.lintegral_gridKernel_eq hv hh m j n π u

/-- The same for the kernel with one free pair of end points `x` and `y`, summed over all shifts. -/
theorem lintegral_open_gridKernel_eq {v : Space → ℝ≥0∞} (hv : Measurable v) {L h : ℝ} (hL : 0 < L)
    (hh : 0 < h) (m j n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (x y : Space) :
    ∑' u : Fin (n + 1) → Fin 3 → ℤ, ∫⁻ X in {X : Fin n → Space | ∀ i, X i ∈ cell L},
        ENNReal.ofReal (gridKernel (energy v L m) h j (Fin.cons x X : Fin (n + 1) → Space)
          fun i => (Fin.cons y X : Fin (n + 1) → Space) (π i) + period L (u i)) =
      ∫⁻ x', ∫⁻ w : Fin n → Fin (j + 1) → Space, (∏ i,
          if π i = 0 then endWeight L h y ((Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Space) i)
          else ∑' u, liftKernel L h u ((Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Space) i)
            ((Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Space) (π i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m)
          (Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Space)))
          ∂(Measure.pi fun _ => planeLegs L j) ∂(startLegs x j) :=
  Unfold.lintegral_open_gridKernel_eq hv hh m j n π x y

/-- **Folding**: summed over all lifts, the gas of legs in the covering space is the gas on the torus. -/
theorem part_planeLegs_eq (v : Space → ℝ≥0∞) (hv : Measurable v) {L h : ℝ} (hL : 0 < L)
    (hh : 0 < h) (m j n : ℕ) :
    part (planeLegs L j) (fun w w' => ∑' u, liftKernel L h u w w') (legEnergy v L h m) n =
      part (cellLegs L j) (legKernel (periodicHeat L h)) (legEnergy v L h m) n :=
  Unfold.part_planeLegs_eq v hv hL hh m j n

/-- The weight of a free open chain of `k + 1` legs from `x` to the lifts of `y`. -/
theorem openChain_planeLegs {L b : ℝ} (hL : 0 < L) (hb : 0 < b) (j k : ℕ) (x y : Space) :
    openChain (planeLegs L j) (fun w w' => ∑' u, liftKernel L (b / (j + 1)) u w w') (startLegs x j)
        (endWeight L (b / (j + 1)) y) k =
      ENNReal.ofReal (periodicHeat L ((k + 1) * b) (y - x)) := by
  have hj : (0 : ℝ) < j + 1 := by positivity
  rw [Unfold.openChain_eq hL (div_pos hb hj), mul_div_cancel₀ b hj.ne']

/-- The second moment of the horizontal winding of a free loop of `k` legs. -/
theorem loopSecond_planeLegs {L b : ℝ} (hL : 0 < L) (hb : 0 < b) (j k : ℕ) (hk : 1 ≤ k) :
    loopSecond (planeLegs L j) (liftKernel L (b / (j + 1))) (fun u => (u 0 : ℝ)) k =
      ENNReal.ofReal (L ^ 3) * ∑' u : Fin 3 → ℤ,
        ENNReal.ofReal ((u 0 : ℝ) ^ 2 * heat (k * b) (period L u)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hj : (0 : ℝ) < j + 1 := by positivity
  rw [Unfold.loopSecond_eq hL (div_pos hb hj), mul_div_cancel₀ b hj.ne', Nat.cast_add_one]

end Bulk

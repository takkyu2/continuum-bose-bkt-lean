-- Physical definitions adapted from BoseGas2D.Definitions by Dave Goel.
-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import BoseGas2D.Model

/-! # Periodizing a measurable pair repulsion in three dimensions

The potential depends on displacement. Taking its even part leaves each even input unchanged.
The kinetic energy is minus the Laplacian. The twist is a total angle.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat ComplexConjugate

namespace Bulk

@[fun_prop]
lemma measurable_pairValue {v : Space → ℝ≥0∞} (hv : Measurable v) (L : ℝ) :
    Measurable (pairValue v L) := by
  unfold pairValue
  exact Measurable.tsum (fun _ => by fun_prop)

lemma pairValue_neg (v : Space → ℝ≥0∞) (L : ℝ) (z : Space) :
    pairValue v L (-z) = pairValue v L z := by
  unfold pairValue
  rw [← (Equiv.neg (Fin 3 → ℤ)).tsum_eq]
  refine tsum_congr fun u => ?_
  have hp : period L ((Equiv.neg (Fin 3 → ℤ)) u) = -period L u := by
    ext i
    simp [period]
  rw [hp,← neg_add,neg_neg,add_comm (v _)]

lemma pairValue_eq {v : Space → ℝ≥0∞} (hv : ∀ x, v (-x) = v x) (L : ℝ) (z : Space) :
    pairValue v L z = ∑' u : Fin 3 → ℤ, v (z + period L u) := by
  unfold pairValue
  refine tsum_congr fun u => ?_
  rw [hv,← mul_two, div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,mul_one]

end Bulk

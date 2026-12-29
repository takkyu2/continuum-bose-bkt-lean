-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.UnfoldHeat

/-!
# The heat kernel on the covering space and on the torus

The periodic heat kernel is written as a sum over images with values in `[0,∞]`. Integrals over the
cell are unfolded to the covering space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

open BoseGas2D.Gas

namespace Bulk.LoopBounds

/-! ### The covering space -/

theorem heat_nonneg {t : ℝ} (ht : 0 ≤ t) (z : Space) : 0 ≤ heat t z := by
  unfold heat; positivity

theorem continuous_heat (t : ℝ) : Continuous (heat t) := by
  unfold heat; fun_prop

@[fun_prop]
theorem measurable_heat (t : ℝ) : Measurable (heat t) := (continuous_heat t).measurable

theorem heat_zero (t : ℝ) : heat t 0 = (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) := by simp [heat]

export Unfold (heat_neg lintegral_heat_mul_heat lintegral_heat
  period_zero period_add period_neg measurableSet_cell volume_cell
  ofReal_periodicHeat periodicHeat_nonneg summable_heat)

theorem lintegral_eq_tsum_cell {L : ℝ} (hL : 0 < L) (f : Space → ℝ≥0∞) :
    ∫⁻ x, f x = ∑' u, ∫⁻ x in cell L, f (x + period L u) :=
  Unfold.lintegral_plane_eq hL f

/-- Invariance under the lattice. -/
def Periodic (L : ℝ) (F : Space → ℝ≥0∞) : Prop := ∀ (u : Fin 3 → ℤ) (x), F (x + period L u) = F x

/-- Unfolding of an integral over the cell. -/
theorem lintegral_cell_unfold {L : ℝ} (hL : 0 < L) {g F : Space → ℝ≥0∞} (hg : Measurable g)
    (hF : Measurable F) (hp : Periodic L F) :
    ∫⁻ x in cell L, (∑' u : Fin 3 → ℤ, g (x + period L u)) * F x = ∫⁻ x, g x * F x := by
  rw [lintegral_eq_tsum_cell hL, ← lintegral_tsum fun u => by fun_prop]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun u => by rw [hp u x]

/-! ### The periodic heat kernel -/

/-- The periodic heat kernel with values in `[0,∞]`. -/
def pheat (L t : ℝ) (z : Space) : ℝ≥0∞ := ∑' u : Fin 3 → ℤ, ENNReal.ofReal (heat t (z + period L u))

@[fun_prop]
theorem measurable_pheat (L t : ℝ) : Measurable (pheat L t) := by
  unfold pheat
  exact Measurable.tsum fun u => by fun_prop

theorem pheat_neg (L t : ℝ) (z : Space) : pheat L t (-z) = pheat L t z := by
  unfold pheat
  rw [← (Equiv.neg (Fin 3 → ℤ)).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [Equiv.neg_apply, period_neg, ← neg_add, heat_neg]

theorem pheat_add_period (L t : ℝ) (z : Space) (u : Fin 3 → ℤ) :
    pheat L t (z + period L u) = pheat L t z := by
  unfold pheat
  rw [← (Equiv.addLeft u).tsum_eq (fun u' => ENNReal.ofReal (heat t (z + period L u')))]
  refine tsum_congr fun u' => ?_
  rw [Equiv.coe_addLeft, period_add, add_assoc]

theorem pheat_sub_add_period (L t : ℝ) (z y : Space) (u : Fin 3 → ℤ) :
    pheat L t (z + period L u - y) = pheat L t (z - y) := by
  rw [add_sub_right_comm, pheat_add_period]

theorem pheat_sub_comm (L t : ℝ) (z y : Space) : pheat L t (z - y) = pheat L t (y - z) := by
  rw [← neg_sub, pheat_neg]

theorem periodic_pheat_sub (L t : ℝ) (z : Space) : Periodic L fun x => pheat L t (z - x) := by
  intro u x
  change pheat L t _ = pheat L t _
  rw [pheat_sub_comm, pheat_sub_add_period, pheat_sub_comm]

/-- One step on the torus is one step in the covering space. -/
theorem lintegral_cell_pheat_mul {L : ℝ} (hL : 0 < L) (t : ℝ) (y : Space) {F : Space → ℝ≥0∞}
    (hF : Measurable F) (hp : Periodic L F) :
    ∫⁻ x in cell L, pheat L t (x - y) * F x = ∫⁻ x, ENNReal.ofReal (heat t (x - y)) * F x := by
  rw [← lintegral_cell_unfold hL (by fun_prop) hF hp]
  refine lintegral_congr fun x => ?_
  unfold pheat
  simp_rw [add_sub_right_comm]

/-- The semigroup property on the torus. -/
theorem lintegral_pheat_mul_pheat {L s t : ℝ} (hL : 0 < L) (hs : 0 < s) (ht : 0 < t)
    (y z : Space) :
    ∫⁻ x in cell L, pheat L s (x - y) * pheat L t (z - x) = pheat L (s + t) (z - y) := by
  rw [lintegral_cell_pheat_mul hL s y (by fun_prop) (periodic_pheat_sub L t z)]
  unfold pheat
  simp_rw [← ENNReal.tsum_mul_left]
  rw [lintegral_tsum fun u => by fun_prop]
  refine tsum_congr fun u => ?_
  simp_rw [← add_sub_right_comm]
  exact lintegral_heat_mul_heat hs ht y _

theorem lintegral_cell_pheat {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (y : Space) :
    ∫⁻ x in cell L, pheat L t (x - y) = 1 := by
  have h := lintegral_cell_pheat_mul hL t y (F := fun _ => 1) measurable_const fun _ _ => rfl
  simp only [mul_one] at h
  rw [h, lintegral_sub_right_eq_self (fun x : Space => ENNReal.ofReal (heat t x)),
    lintegral_heat ht]

theorem two_mul_le_sq_add_sq (p q : ℝ≥0∞) : 2 * (p * q) ≤ p * p + q * q := by
  rcases eq_or_ne p ∞ with rfl | hp
  · simp
  rcases eq_or_ne q ∞ with rfl | hq
  · simp
  lift p to NNReal using hp
  lift q to NNReal using hq
  norm_cast
  have h := two_mul_le_add_sq p q
  simpa [sq, mul_assoc] using h

/-- The periodic heat kernel is largest at the origin. -/
theorem pheat_le_zero {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (z : Space) :
    pheat L t z ≤ pheat L t 0 := by
  have h2 : 0 < t / 2 := by positivity
  have h3 : t = t / 2 + t / 2 := by ring
  have key : 2 * pheat L t z ≤ 2 * pheat L t 0 := by
    calc 2 * pheat L t z
        = ∫⁻ x in cell L, 2 * (pheat L (t / 2) (x - 0) * pheat L (t / 2) (z - x)) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_pheat_mul_pheat hL h2 h2, ← h3,
            sub_zero]
      _ ≤ ∫⁻ x in cell L, (pheat L (t / 2) (x - 0) * pheat L (t / 2) (0 - x) +
            pheat L (t / 2) (x - z) * pheat L (t / 2) (z - x)) := by
          refine lintegral_mono fun x => ?_
          have := two_mul_le_sq_add_sq (pheat L (t / 2) (x - 0)) (pheat L (t / 2) (z - x))
          rwa [pheat_sub_comm L _ 0 x, pheat_sub_comm L _ x z]
      _ = 2 * pheat L t 0 := by
          rw [lintegral_add_left (by fun_prop), lintegral_pheat_mul_pheat hL h2 h2,
            lintegral_pheat_mul_pheat hL h2 h2, ← h3, sub_self, sub_self, two_mul]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 key

/-- The periodic heat kernel at the origin decreases in time. -/
theorem pheat_zero_anti {L t t' : ℝ} (hL : 0 < L) (ht : 0 < t) (htt : t ≤ t') :
    pheat L t' 0 ≤ pheat L t 0 := by
  rcases htt.eq_or_lt with rfl | hlt
  · rfl
  have h1 : 0 < t' - t := by linarith
  calc pheat L t' 0 = ∫⁻ x in cell L, pheat L (t' - t) (x - 0) * pheat L t (0 - x) := by
        rw [lintegral_pheat_mul_pheat hL h1 ht]; simp
    _ ≤ ∫⁻ x in cell L, pheat L (t' - t) (x - 0) * pheat L t 0 := by
        gcongr; exact pheat_le_zero hL ht _
    _ = pheat L t 0 := by
        rw [lintegral_mul_const _ (by fun_prop), lintegral_cell_pheat hL h1, one_mul]

theorem pheat_ne_top {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (z : Space) :
    pheat L t z ≠ ∞ := by
  rw [pheat,← ofReal_periodicHeat hL ht]
  exact ENNReal.ofReal_ne_top

theorem le_pheat_zero {L t : ℝ} :
    ENNReal.ofReal ((4 * Real.pi * t) ^ (-(3/2:ℝ))) ≤ pheat L t 0 := by
  simpa [pheat,heat_zero,period_zero] using
    (ENNReal.le_tsum (f := fun u => ENNReal.ofReal (heat t (0 + period L u))) 0)

end Bulk.LoopBounds

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Adapted from UnfoldChain for arbitrary tests of three-component loop windings, 2026.
module

public import Bulk.LapMark
public import Bulk.UnfoldChain

/-! # Unfolding the translation vector of the entire cycle -/

public section
noncomputable section

open Equiv
namespace Bulk.Unfold

open MeasureTheory Set
open scoped ENNReal
open BoseGas2D.Gas

lemma circle_start (L h : ℝ) (j k : ℕ) (p : (Fin 3 → ℤ) → ℝ≥0∞) : ∀ (w : Fin (k + 1) → Fin (j + 1) → Space) (u : Fin (k + 1) → Fin 3 → ℤ),
      (∏ i, liftKernel L h (u i) (w i) (w (finRotate (k + 1) i))) *
          p (∑ i, u i) =
        p (∑ i, u i) * chainWeight L h u w (w 0 0) := by
    intro w u
    rw [mul_comm, chainWeight, Fin.prod_univ_castSucc, finRotate_last, liftKernel_eq,
      liftKernel_eq L h (u (Fin.last k))]
    congr 2
    · refine Finset.prod_congr rfl fun i _ => ?_
      congr 2
      ext
      simp

lemma meas_diag (L h : ℝ) (j k : ℕ) : ∀ u : Fin (k + 1) → Fin 3 → ℤ, Measurable fun w : Fin (k + 1) → Fin (j + 1) → Space =>
      chainWeight L h u w (w 0 0) := fun u => by fun_prop
  -- the integral over a loop with given lifts
lemma circle_trace (L h : ℝ) (j k : ℕ) : ∀ u : Fin (k + 1) → Fin 3 → ℤ, ∫⁻ w : Fin (k + 1) → Fin (j + 1) → Space,
      chainWeight L h u w (w 0 0) ∂(Measure.pi fun _ => planeLegs L j) =
        ∫⁻ x in cell L, chainIntegral L h j k u x x := by
    intro u
    have hm2 : Measurable fun q : Fin (j + 1) → Space => ∫⁻ w : Fin k → Fin (j + 1) → Space,
        chainWeight L h u (Fin.cons q w) (q 0) ∂(Measure.pi fun _ => planeLegs L j) := by
      refine Measurable.lintegral_prod_right' (f := fun p : (Fin (j + 1) → Space) ×
        (Fin k → Fin (j + 1) → Space) => chainWeight L h u (Fin.cons p.1 p.2) (p.1 0)) ?_
      fun_prop
    rw [lintegral_pi_cons _ (meas_diag L h j k u)]
    simp_rw [Fin.cons_zero]
    rw [lintegral_planeLegs L j hm2]
    simp_rw [Fin.cons_zero, chainIntegral]

lemma circle_shift (L h : ℝ) (j k : ℕ) (p : (Fin 3 → ℤ) → ℝ≥0∞) :
    Lap.circle (planeLegs L j) (liftKernel L h) p (k + 1) =
      ∑' u : Fin (k + 1) → Fin 3 → ℤ, p (∑ i, u i) *
        ∫⁻ x in cell L, chainIntegral L h j k u x x := by
  have hm := meas_diag L h j k
  have h1 := circle_start L h j k p
  have h2 := circle_trace L h j k
  unfold Lap.circle
  simp_rw [h1]
  rw [lintegral_tsum fun u => ((hm u).const_mul _).aemeasurable]
  have h6 : ∀ u : Fin (k + 1) → Fin 3 → ℤ, ∫⁻ w : Fin (k + 1) → Fin (j + 1) → Space,
      p (∑ i, u i) * chainWeight L h u w (w 0 0)
        ∂(Measure.pi fun _ => planeLegs L j) =
      p (∑ i, u i) * ∫⁻ x in cell L, chainIntegral L h j k u x x :=
    fun u => by rw [lintegral_const_mul _ (hm u), h2]
  exact tsum_congr h6

attribute [local irreducible] chainIntegral

theorem circle_eq {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (j k : ℕ) (p : (Fin 3 → ℤ) → ℝ≥0∞) :
    Lap.circle (planeLegs L j) (liftKernel L h) p (k + 1) =
      ENNReal.ofReal (L ^ 3) * ∑' u : Fin 3 → ℤ,
        p u * ENNReal.ofReal (heat ((k + 1) * ((j + 1) * h)) (period L u)) := by
  refine (circle_shift L h j k p).trans ?_
  have hmc : ∀ u, Measurable fun x => chainIntegral L h j k u x x := fun u =>
    (measurable_chainIntegral L hh j k u).comp (measurable_id.prodMk measurable_id)
  have h3 : ∑' u : Fin (k + 1) → Fin 3 → ℤ, p (∑ i, u i) *
      ∫⁻ x in cell L, chainIntegral L h j k u x x =
      ∫⁻ x in cell L, ∑' u : Fin (k + 1) → Fin 3 → ℤ, p (∑ i, u i) *
        chainIntegral L h j k u x x := by
    rw [lintegral_tsum fun u => ((hmc u).const_mul _).aemeasurable]
    exact tsum_congr fun u => (lintegral_const_mul _ (hmc u)).symm
  refine h3.trans ?_
  have h4 : ∀ x, ∑' u : Fin (k + 1) → Fin 3 → ℤ, p (∑ i, u i) *
      chainIntegral L h j k u x x = ∑' U : Fin 3 → ℤ, p U *
        ENNReal.ofReal (heat ((k + 1) * ((j + 1) * h)) (period L U)) := by
    intro x
    have h5 := tsum_chainIntegral hL hh j x k (fun U => p U) x
    simpa only [add_sub_cancel_left] using h5
  refine (lintegral_congr h4).trans ?_
  rw [setLIntegral_const,volume_cell hL,mul_comm]

end Bulk.Unfold

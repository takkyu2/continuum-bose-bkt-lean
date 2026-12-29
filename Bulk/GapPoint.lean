-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the three-dimensional model with nonradial repulsion.
module

public import Bulk.DefectBoundArm
import Bulk.UnfoldChain

/-!
# Mean values over one free arm

The density of one position and interchange of two bridge integrals.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.DefectBound

/-! ### One position -/

/-- The weight of the free legs from `x` to `z` with a function of one inner position. -/
theorem lintegral_leg_mul {h : ℝ} (hh : 0 < h) (z : Space) {φ : Space → ℝ≥0∞} (hφ : Measurable φ) :
    ∀ (j : ℕ) (i : Fin j) (x : Space),
      ∫⁻ Q : Fin j → Space,
          legKernel (heat h) (Fin.cons x Q : Fin (j + 1) → Space) (fun _ => z) * φ (Q i) =
        ∫⁻ y, ENNReal.ofReal (heat (((i : ℕ) + 1) * h) (y - x)) *
          ENNReal.ofReal (heat (((j : ℝ) - (i : ℕ)) * h) (z - y)) * φ y
  | 0, i, _ => i.elim0
  | j + 1, i, x => by
    have hm : Measurable fun Q : Fin (j + 1) → Space =>
        legKernel (heat h) (Fin.cons x Q : Fin (j + 1 + 1) → Space) (fun _ => z) * φ (Q i) :=
      Measurable.mul (by fun_prop) (hφ.comp (measurable_pi_apply i))
    rw [volume_pi, Unfold.lintegral_pi_cons _ hm, ← volume_pi]
    have h1 : ∀ (x₁ : Space) (Q : Fin j → Space),
        legKernel (heat h) (Fin.cons x (Fin.cons x₁ Q : Fin (j + 1) → Space) :
          Fin (j + 1 + 1) → Space) (fun _ => z) =
        ENNReal.ofReal (heat h (x₁ - x)) *
          legKernel (heat h) (Fin.cons x₁ Q : Fin (j + 1) → Space) (fun _ => z) := by
      intro x₁ Q
      rw [Unfold.legKernel_cons (heat h) x (Fin.cons x₁ Q : Fin (j + 1) → Space)
        (fun _ => z) (fun _ => z) rfl, Fin.cons_zero]
    simp_rw [h1]
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp only [Fin.cons_zero, Fin.val_zero]
      refine lintegral_congr fun x₁ => ?_
      rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
        Unfold.lintegral_free_leg hh]
      push_cast
      simp
    · simp only [Fin.cons_succ]
      have h2 : ∀ x₁ : Space, ∫⁻ Q : Fin j → Space, ENNReal.ofReal (heat h (x₁ - x)) *
            legKernel (heat h) (Fin.cons x₁ Q : Fin (j + 1) → Space) (fun _ => z) * φ (Q i') =
          ∫⁻ y, ENNReal.ofReal (heat h (x₁ - x)) *
            (ENNReal.ofReal (heat (((i' : ℕ) + 1) * h) (y - x₁)) *
              ENNReal.ofReal (heat (((j : ℝ) - (i' : ℕ)) * h) (z - y)) * φ y) := by
        intro x₁
        simp_rw [mul_assoc (ENNReal.ofReal (heat h (x₁ - x)))]
        have hm3 : Measurable fun Q : Fin j → Space =>
            legKernel (heat h) (Fin.cons x₁ Q : Fin (j + 1) → Space) (fun _ => z) * φ (Q i') :=
          Measurable.mul (by fun_prop) (hφ.comp (measurable_pi_apply i'))
        have hm4 : Measurable fun y : Space =>
            ENNReal.ofReal (heat (((i' : ℕ) + 1) * h) (y - x₁)) *
              ENNReal.ofReal (heat (((j : ℝ) - (i' : ℕ)) * h) (z - y)) * φ y :=
          Measurable.mul (by fun_prop) hφ
        rw [lintegral_const_mul _ hm3, lintegral_leg_mul hh z hφ j i' x₁,
          lintegral_const_mul _ hm4]
      simp_rw [h2]
      have hm2 : Measurable fun p : Space × Space => ENNReal.ofReal (heat h (p.1 - x)) *
            (ENNReal.ofReal (heat (((i' : ℕ) + 1) * h) (p.2 - p.1)) *
              ENNReal.ofReal (heat (((j : ℝ) - (i' : ℕ)) * h) (z - p.2)) * φ p.2) :=
        Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop) (hφ.comp measurable_snd))
      rw [lintegral_lintegral_swap hm2.aemeasurable]
      refine lintegral_congr fun y => ?_
      have h3 : ∀ x₁ : Space, ENNReal.ofReal (heat h (x₁ - x)) *
            (ENNReal.ofReal (heat (((i' : ℕ) + 1) * h) (y - x₁)) *
              ENNReal.ofReal (heat (((j : ℝ) - (i' : ℕ)) * h) (z - y)) * φ y) =
          ENNReal.ofReal (heat h (x₁ - x)) * ENNReal.ofReal (heat (((i' : ℕ) + 1) * h) (y - x₁)) *
            (ENNReal.ofReal (heat (((j : ℝ) - (i' : ℕ)) * h) (z - y)) * φ y) := fun x₁ => by ring
      simp_rw [h3]
      rw [lintegral_mul_const _ (by fun_prop),
        Unfold.lintegral_heat_mul_heat hh (by positivity), mul_assoc, Fin.val_succ]
      push_cast
      congr 4 <;> ring

theorem armIntegral_apply {h : ℝ} (hh : 0 < h) {j : ℕ} (a z : Space) {φ : Space → ℝ≥0∞}
    (hφ : Measurable φ) (i : Fin j) :
    armIntegral h a z (fun w : Fin (j + 1) → Space => φ (w i.succ)) =
      ∫⁻ y, ENNReal.ofReal (heat (((i : ℕ) + 1) * h) (y - a)) *
        ENNReal.ofReal (heat (((j : ℝ) - (i : ℕ)) * h) (z - y)) * φ y := by
  have hm : Measurable fun w : Fin (j + 1) → Space =>
      legKernel (heat h) w (fun _ => z) * φ (w i.succ) :=
    Measurable.mul (by fun_prop) (hφ.comp (measurable_pi_apply _))
  unfold armIntegral
  rw [Unfold.lintegral_startLegs a j hm]
  simp_rw [Fin.cons_succ]
  exact lintegral_leg_mul hh z hφ j i a

theorem armIntegral_comm {h : ℝ} {j : ℕ} (a a' z z' : Space)
    {f : (Fin (j + 1) → Space) → (Fin (j + 1) → Space) → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    armIntegral h a z (fun w => armIntegral h a' z' (f w)) =
      armIntegral h a' z' (fun w' => armIntegral h a z fun w => f w w') := by
  have hK : ∀ b y : Space, Measurable fun w : Fin (j + 1) → Space =>
      legKernel (heat h) w fun _ => y := fun b y => by fun_prop
  unfold armIntegral
  have h1 : ∀ w : Fin (j + 1) → Space, legKernel (heat h) w (fun _ => z) *
      ∫⁻ w', legKernel (heat h) w' (fun _ => z') * f w w' ∂startLegs a' j =
      ∫⁻ w', legKernel (heat h) w (fun _ => z) *
        (legKernel (heat h) w' (fun _ => z') * f w w') ∂startLegs a' j := fun w =>
    (lintegral_const_mul _ ((hK a z').mul (hf.comp (measurable_const.prodMk measurable_id)))).symm
  have h2 : ∀ w' : Fin (j + 1) → Space, legKernel (heat h) w' (fun _ => z') *
      ∫⁻ w, legKernel (heat h) w (fun _ => z) * f w w' ∂startLegs a j =
      ∫⁻ w, legKernel (heat h) w' (fun _ => z') *
        (legKernel (heat h) w (fun _ => z) * f w w') ∂startLegs a j := fun w' =>
    (lintegral_const_mul _ ((hK a z).mul (hf.comp (measurable_id.prodMk measurable_const)))).symm
  simp_rw [h1, h2]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun w' => lintegral_congr fun w => ?_
    ring
  · exact (((hK a z).comp measurable_fst).mul (((hK a z').comp measurable_snd).mul hf)).aemeasurable

end Bulk.DefectBound

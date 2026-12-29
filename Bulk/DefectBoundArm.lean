-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.ContactBoundReflect
import Bulk.UnfoldChain

/-!
# Mean values over one free arm

Free bridge normalization and elementary integration rules.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.DefectBound

theorem armIntegral_one {h : ℝ} (hh : 0 < h) {j : ℕ} (a z : Space) :
    armIntegral h a z (fun _ : Fin (j + 1) → Space => 1) =
      ENNReal.ofReal (heat ((j + 1) * h) (z - a)) := by
  unfold armIntegral
  simp_rw [mul_one]
  rw [Unfold.lintegral_startLegs a j (by fun_prop), Unfold.lintegral_free_leg hh]

theorem armIntegral_const {h : ℝ} (hh : 0 < h) {j : ℕ} (a z : Space) (c : ℝ≥0∞) :
    armIntegral h a z (fun _ : Fin (j + 1) → Space => c) =
      ENNReal.ofReal (heat ((j + 1) * h) (z - a)) * c := by
  rw [← armIntegral_one hh]
  unfold armIntegral
  simp_rw [mul_one]
  exact lintegral_mul_const _ (by fun_prop)

/-! ### Linearity -/

theorem armIntegral_mono {h : ℝ} {j : ℕ} {a z : Space} {f g : (Fin (j + 1) → Space) → ℝ≥0∞}
    (hfg : ∀ᵐ w ∂startLegs a j, f w ≤ g w) : armIntegral h a z f ≤ armIntegral h a z g :=
  lintegral_mono_ae (hfg.mono fun _ hw => mul_le_mul_right hw _)

theorem armIntegral_add {h : ℝ} {j : ℕ} (a z : Space) (f : (Fin (j + 1) → Space) → ℝ≥0∞)
    {g : (Fin (j + 1) → Space) → ℝ≥0∞} (hg : Measurable g) :
    armIntegral h a z (fun w => f w + g w) = armIntegral h a z f + armIntegral h a z g := by
  unfold armIntegral
  simp_rw [mul_add]
  exact lintegral_add_right _ (Measurable.mul (by fun_prop) hg)

theorem armIntegral_const_mul {h : ℝ} {j : ℕ} (a z : Space) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (f : (Fin (j + 1) → Space) → ℝ≥0∞) :
    armIntegral h a z (fun w => c * f w) = c * armIntegral h a z f := by
  unfold armIntegral
  simp_rw [mul_left_comm _ c]
  exact lintegral_const_mul' _ _ hc

theorem armIntegral_sum {h : ℝ} {j : ℕ} (a z : Space) {ι : Type*} (s : Finset ι)
    {f : ι → (Fin (j + 1) → Space) → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    armIntegral h a z (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, armIntegral h a z (f i) := by
  unfold armIntegral
  simp_rw [Finset.mul_sum]
  exact lintegral_finsetSum _ fun i _ => Measurable.mul (by fun_prop) (hf i)

/-- Almost all arms start at their starting point. -/
theorem ae_startLegs (a : Space) (j : ℕ) : ∀ᵐ w ∂startLegs a j, w 0 = a := by
  have h1 : ∀ᵐ x ∂(if (0 : Fin (j + 1)) = 0 then Measure.dirac a else volume : Measure Space),
      x = a := by
    rw [if_pos rfl, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  unfold startLegs
  exact (Measure.tendsto_eval_ae_ae (μ := fun k : Fin (j + 1) =>
    (if k = 0 then Measure.dirac a else volume : Measure Space)) (i := 0)).eventually h1

end Bulk.DefectBound

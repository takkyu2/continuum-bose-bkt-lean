module

public import Gas.Bath
public import BoseGas2D.Gas.DefectBoundArm
import BoseGas2D.Gas.ArmExpansionTools

/-! # A volume- and mesh-independent floor for short confined bridges -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Tube
open Bath

variable {t h : ℝ} {j k : ℕ}

def radius (t : ℝ) := 10 * (1 + t)

def bridge (t : ℝ) := (4 * Real.pi * t)⁻¹ * Real.exp (-9 / (4*t)) / 2

def stay (t : ℝ) : Leg j → ℝ≥0∞ :=
  {w : Leg j | Confined (radius t) w}.indicator 1

def tube (t h : ℝ) (z : Plane) (w : Leg j) :=
  legKernel (heat h) w (fun _ => z) * stay t w

lemma bridge_pos (ht : 0 < t) : 0 < bridge t := by unfold bridge; positivity

lemma stay_meas (t : ℝ) (j : ℕ) : Measurable (stay (j := j) t) :=
  measurable_const.indicator (ContactBound.measurableSet_confined _ _)

lemma tube_meas (t h : ℝ) (j : ℕ) (z : Plane) : Measurable (tube (j := j) t h z) :=
  (Unfold.measurable_legKernel_heat h measurable_id measurable_const).mul (stay_meas t j)

lemma escape_small (ht : 0 < t) : 4 * Real.exp (-7 * (1+t)^2/t) ≤ 1/2 := by
  rw [show -7 * (1+t)^2/t = -(7*(1+t)^2/t) by ring, Real.exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h : 7 ≤ 7*(1+t)^2/t := by rw [le_div_iff₀ ht]; nlinarith
  linarith [Real.add_one_le_exp (7*(1+t)^2/t)]

lemma stay_lower (hh : 0 < h) (ht : 0 < t) (he : ((j:ℝ)+1)*h = t) (x z : Plane)
    (hz : ‖z-x‖ ≤ 3) :
    ENNReal.ofReal (bridge t) ≤ ∫⁻ w, tube t h z w ∂startLegs x j := by
  have hs : 0 < 1+t := by positivity
  let bad : Leg j → ℝ≥0∞ := {w : Leg j | ¬ Confined (radius t) w}.indicator 1
  have hbad : Measurable bad :=
    measurable_const.indicator (ContactBound.measurableSet_confined _ _).compl
  have h₁ : armIntegral h x z bad ≤ ENNReal.ofReal (heat t (z-x) / 2) := by
    have h := ContactBound.escape_le (j := j) hh hs x z (by linarith)
    rw [he] at h
    exact h.trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right (escape_small ht) (heat_nonneg ht.le _)).trans_eq (by ring)))
  have h₂ : armIntegral h x z (stay (j := j) t) + armIntegral h x z bad =
      ENNReal.ofReal (heat t (z-x)) := by
    have ho := DefectBound.armIntegral_one (j := j) hh x z
    rw [he] at ho
    rw [← DefectBound.armIntegral_add x z _ hbad, ← ho]
    congr 1
    funext w
    by_cases hw : Confined (radius t) w <;> simp [bad,stay,hw]
  have h₃ : bridge t ≤ heat t (z-x) / 2 := by
    unfold bridge heat
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))) (by positivity)) (by norm_num)
    nlinarith [norm_nonneg (z-x)]
  apply (ENNReal.add_le_add_iff_right (show ENNReal.ofReal (heat t (z-x) / 2) ≠ ∞ from
    ENNReal.ofReal_ne_top)).mp
  rw [← ENNReal.ofReal_add (bridge_pos ht).le (div_nonneg (heat_nonneg ht.le _) (by norm_num))]
  exact (ENNReal.ofReal_le_ofReal (by linarith : bridge t + heat t (z-x) / 2 ≤ heat t (z-x))).trans
    (h₂.symm.le.trans (add_le_add le_rfl h₁))

theorem many (hh : 0 < h) (ht : 0 < t) (he : ((j:ℝ)+1)*h = t) (X Z : Fin k → Plane)
    (hz : ∀ i, ‖Z i - X i‖ ≤ 3) :
    ENNReal.ofReal (bridge t)^k ≤
      ∫⁻ w, ∏ i, tube t h (Z i) (w i) ∂Measure.pi fun i => startLegs (X i) j := by
  have hm (i : Fin k) : Measurable (tube (j := j) t h (Z i)) := tube_meas t h j _
  have hc : ENNReal.ofReal (bridge t)^k = ∏ _i : Fin k, ENNReal.ofReal (bridge t) := by simp
  rw [ArmExpansion.lintegral_fin_prod _ hm, hc]
  exact Finset.prod_le_prod' fun i _ => stay_lower hh ht he (X i) (Z i) (hz i)

end BoseGas2D.Gas.Tube

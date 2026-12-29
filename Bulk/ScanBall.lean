module

public import Bulk.ScanEndpoints
public import Bulk.SpreadSeed

/-! # From a bound on every unit ball to a global heat-kernel estimate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}

open Metric

lemma vol_unit (a : Space) :
    volume (ball a 1) = ENNReal.ofReal (Spread.vol 1) := by
  rw [Measure.addHaar_ball_center,Spread.vol,measureReal_def,ENNReal.ofReal_toReal]
  exact measure_ball_ne_top

lemma sweep {f g : Space → ℝ≥0∞} {C ε : ℝ≥0∞} (x : Space)
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ a b, ‖b-a‖ < 1 → f a ≤ C * kernel 96 (b-x) * g a)
    (he : ∀ b, ∫⁻ a in ball b 1, g a ≤ ε) :
    ENNReal.ofReal (Spread.vol 1) * (∫⁻ a, f a) ≤ C * ε := by
  let F (a b : Space) := (ball a 1).indicator (fun _ => f a) b
  have hF : Measurable (Function.uncurry F) := by
    exact (hf.comp measurable_fst).indicator (measurableSet_lt
      (measurable_snd.dist measurable_fst) measurable_const)
  have hid (a : Space) : ∫⁻ b, F a b = ENNReal.ofReal (Spread.vol 1) * f a := by
    unfold F
    rw [lintegral_indicator measurableSet_ball,setLIntegral_const,vol_unit,mul_comm]
  have h₁ (b : Space) : ∫⁻ a, F a b ≤ C * kernel 96 (b-x) * ε := by
    calc
      _ ≤ ∫⁻ a, (ball b 1).indicator (fun a => C * kernel 96 (b-x) * g a) a := by
        apply lintegral_mono
        intro a
        by_cases hb : b ∈ ball a 1
        · simpa only [F,indicator_of_mem hb,indicator_of_mem (mem_ball'.mpr
            (show dist b a < 1 from hb))] using h a b (by rwa [← dist_eq_norm])
        simp [F,hb]
      _ ≤ _ := by
        rw [lintegral_indicator measurableSet_ball,lintegral_const_mul _ hg]
        exact mul_le_mul_right (he b) _
  rw [← lintegral_const_mul _ hf, ← show (fun a => ∫⁻ b, F a b) =
    fun a => ENNReal.ofReal (Spread.vol 1) * f a from funext hid,
    lintegral_lintegral_swap hF.aemeasurable]
  refine (lintegral_mono h₁).trans_eq ?_
  have hx : Measurable fun b => kernel 96 (b-x) := by fun_prop
  rw [lintegral_mul_const _ (hx.const_mul C),lintegral_const_mul _ hx,
    lintegral_sub_right_eq_self (kernel 96) x]
  simp [kernel,Unfold.lintegral_heat (by norm_num : (0:ℝ) < 96)]

end Bulk.Scan

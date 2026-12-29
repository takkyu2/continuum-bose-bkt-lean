module

public import Bulk.VisitBoundBridge
public import Bulk.DefectBoundArm
public import Bulk.FreePathsLong
public import Bulk.Triangular

/-! # The two endpoints of a buffered walk -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}

open Unfold

def kernel (t : ℝ) (x : Space) := ENNReal.ofReal (heat t x)

@[fun_prop] lemma meas_kernel (t : ℝ) : Measurable (kernel t) :=
  (measurable_heat t).ennreal_ofReal

lemma walk_end (hh : 0 < h) (a : Space) (hr : 0 < r)
    {F : Space → ℝ≥0∞} (hF : Measurable F) :
    walkIntegral h a (fun w : Arm r => F (w (Fin.last r))) =
      ∫⁻ z, kernel (r*h) (z-a) * F z := by
  cases r with
  | zero => omega
  | succ j =>
    have he := FreePaths.walkIntegral_eq_lintegral (h:=h) (j:=j) a
      (S:=Set.univ) MeasurableSet.univ hF
    simpa [kernel,DefectBound.armIntegral_one hh,Set.indicator_univ,Pi.one_def] using he

lemma collapse (hh : 0 < h) (hr : 0 < r) {F : Space → Space → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (σ σ' : ℝ) (x x' : Space) :
    bridgeIntegral h σ σ' r (fun w => F (w 0) (w (Fin.last r))) x x' =
      ∫⁻ a, ∫⁻ z, (kernel σ (a-x) * kernel σ' (x'-z)) * (kernel (r*h) (z-a) * F a z) := by
  have hf : Measurable fun w : Arm r => F (w 0) (w (Fin.last r)) :=
    hF.comp (f:=fun w : Arm r => (w 0,w (Fin.last r))) (by fun_prop)
  rw [VisitBound.bridgeIntegral_eq _ _ _ _ hf]
  refine lintegral_congr fun a => ?_
  have hm : Measurable (F a) := hF.comp (measurable_prodMk_left (x:=a))
  have he := walk_end hh a hr (F:=fun z => kernel σ' (x'-z) * F a z) (by fun_prop)
  refine Eq.trans (congrArg (ENNReal.ofReal (heat σ (a-x)) * ·) (Eq.trans ?_ he)) ?_
  · unfold walkIntegral
    refine lintegral_congr_ae ?_
    filter_upwards [DefectBound.ae_startLegs a r] with w hw
    rw [hw]
    rfl
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun z => by unfold kernel;ring

end Bulk.Scan

module

public import Bulk.UnfoldHeat
public import Bulk.GridGas

/-! # The mean interaction of a three-dimensional path with a fixed trajectory -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Bulk

variable {v : Space → ℝ≥0∞} {L : ℝ}

lemma strength_nn (v : Space → ℝ≥0∞) : 0 ≤ strength v := ENNReal.toReal_nonneg

lemma finite_strength (hv : IsRepulsive v) : (∫⁻ z, v z) ≠ ∞ := by
  obtain ⟨A,hA,ha⟩ := hv.bounded
  obtain ⟨R,hR,hr⟩ := hv.finite_range
  let D := Metric.closedBall (0 : Space) R
  have h : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have hD : volume D < ∞ := (Metric.isBounded_closedBall (x := (0:Space)) (r := R)).measure_lt_top
  apply ne_of_lt
  refine lt_of_le_of_lt (lintegral_mono (g := D.indicator (fun _ => ENNReal.ofReal A))
    (fun z => ?_)) ?_
  · by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]; exact ha z
    · rw [indicator_of_notMem hz, hr z (by simpa [D,Metric.mem_closedBall,dist_zero_right] using hz)]
  · rw [lintegral_indicator h,setLIntegral_const]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD)

lemma pair_integral (hv : IsRepulsive v) (hL : 0 < L) (y : Space) :
    (∫⁻ x in cell L, pairValue v L (x-y)) = ENNReal.ofReal (strength v) := by
  rw [strength, ENNReal.ofReal_toReal (finite_strength hv),
      ← lintegral_sub_right_eq_self v y, Unfold.lintegral_plane_eq hL]
  have hm (u : Fin 3 → ℤ) : Measurable fun z : Space => v (z + period L u - y) :=
    hv.measurable.comp (by fun_prop)
  rw [← lintegral_tsum fun u => (hm u).aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [pairValue_eq hv.even]
  exact tsum_congr fun u => by rw [add_sub_right_comm]

end Bulk

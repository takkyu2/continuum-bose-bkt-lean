module

public import Bulk.ScanAccount

/-! # Volume lost to alternate endpoints with a costly bridge -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

variable {D ν : ℝ}

lemma expensive (hn : 0 ≤ ν) {F : Space → ℝ≥0∞} (hm : Measurable F) (a : Space)
    (h : ∫⁻ y in ball (0:Space) D, F (a+y) ≤ ENNReal.ofReal (ν/32)) :
    volume {z | ‖z-a‖ < D ∧ ¬ F z ≤ ENNReal.ofReal (1/4)} ≤ ENNReal.ofReal (ν/8) := by
  let S := {z | ‖z-a‖ < D ∧ ¬ F z ≤ ENNReal.ofReal (1/4)}
  have hs : MeasurableSet S :=
    (measurableSet_lt (show Measurable fun z => ‖z-a‖ by fun_prop) (measurable_const (a:=D))).inter
      (measurableSet_le hm (measurable_const (a:=ENNReal.ofReal (1/4)))).compl
  have hp : ENNReal.ofReal (1/4) * volume S ≤ ENNReal.ofReal (ν/32) := by
    rw [← setLIntegral_const,← lintegral_indicator hs,← lintegral_add_left_eq_self _ a]
    refine le_trans ?_ h
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun y => ?_
    by_cases hy : a+y ∈ S
    · have hd : y ∈ ball (0:Space) D := by simpa [mem_ball,dist_zero_right] using hy.1
      rw [indicator_of_mem hy,indicator_of_mem hd]
      exact le_of_not_ge hy.2
    · rw [indicator_of_notMem hy]; exact zero_le
  have hp' : ENNReal.ofReal (ν/32) = ENNReal.ofReal (1/4)*ENNReal.ofReal (ν/8) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; ring_nf
  rw [hp'] at hp
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    ENNReal.ofReal_ne_top).mp hp

variable {f : Fee L r} {W : Fin n → Arm r} {O : Finset (Fin n)} {a z : Space}

lemma lost_first (hn : 0 ≤ ν)
    (h : sumCost (f.first D) W O a z ≤ ENNReal.ofReal (ν/32)) :
    volume {y | ‖y-a‖ < D ∧ ¬ sumCost f W O a y ≤ ENNReal.ofReal (1/4)} ≤
      ENNReal.ofReal (ν/8) := by
  have hm (i : Fin n) : Measurable fun y => f.cost (W i) a y :=
    f.meas.comp (f:=fun y => (W i,a,y)) (by fun_prop)
  refine expensive hn (Finset.measurable_fun_sum O fun i _ => hm i) a ?_
  have he (i) : Measurable fun y => f.cost (W i) a (a+y) := (hm i).comp (by fun_prop : Measurable fun y => a+y)
  rw [lintegral_finsetSum _ (fun i _ => he i)]
  exact h

lemma lost_second (hn : 0 ≤ ν)
    (h : sumCost (f.second D) W O a z ≤ ENNReal.ofReal (ν/32)) :
    volume {y | ‖y-z‖ < D ∧ ¬ sumCost f W O y z ≤ ENNReal.ofReal (1/4)} ≤
      ENNReal.ofReal (ν/8) := by
  have hm (i : Fin n) : Measurable fun y => f.cost (W i) y z :=
    f.meas.comp (f:=fun y => (W i,y,z)) (by fun_prop)
  refine expensive hn (Finset.measurable_fun_sum O fun i _ => hm i) z ?_
  have he (i) : Measurable fun y => f.cost (W i) (z+y) z := (hm i).comp (by fun_prop : Measurable fun y => z+y)
  rw [lintegral_finsetSum _ (fun i _ => he i)]
  exact h

end Bulk.Scan

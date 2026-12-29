module

public import Bulk.GapCover

/-! # Two separated bridges have a uniformly small mean defect -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gap

open MeasureTheory Set Classical DefectBound
open scoped ENNReal
open Unfold
variable {v : Space → ℝ≥0∞} {L h s t u ζ δ B ρ : ℝ} {m n j : ℕ} {a a' z z' : Space}


lemma cost_bound (hv : IsRepulsive v) (hL : 20*s < L) (hs : 0 < s)
    (hh : 0 < h) (hB : 1 ≤ B) (hd : s^2/B ≤ (j+1:ℝ)*h)
    (ha : ‖z-a‖ ≤ 6*s) (hz : 0 < ζ) (w' : Path j) :
    armIntegral h a z (fun w => cost v L s h ζ a z w w') ≤
      ENNReal.ofReal (scale B ζ * (4 * √((j+1:ℝ)*h)) * strength v * heat ((j+1:ℝ)*h) (z-a)) := by
  let F (i : Fin (j+1)) (w : Path j) := ENNReal.ofReal h * toll v L s h ζ a z i (w' i) (w i)
  have hm i : Measurable (F i) :=
    (meas_fee (x:=fun _ : Path j => w' i) (y:=fun w => w i) hv.measurable L s
      ((i:ℕ)*h) (((j+1:ℝ)-(i:ℕ))*h) ζ a z measurable_const (measurable_pi_apply _)).const_mul _
  let H := heat ((j+1:ℝ)*h) (z-a)
  have hH : 0 ≤ H := Unfold.heat_nonneg (by positivity) _
  have hK : 0 ≤ scale B ζ := by unfold scale; positivity
  have hv' : 0 ≤ strength v := ENNReal.toReal_nonneg
  unfold cost
  rw [armIntegral_sum _ _ _ hm]
  calc
    _ ≤ ∑ i : Fin (j+1), ENNReal.ofReal (scale B ζ * (h*clock h i) * strength v * H) := by
      apply Finset.sum_le_sum
      intro i _
      unfold F
      rw [armIntegral_const_mul _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (one_bound hv hL hs hh hB hd ha hz i (w' i)) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hh.le]
      dsimp [H]; ring_nf
    _ ≤ _ := by
      have hnn (i : Fin (j+1)) : 0 ≤ scale B ζ * (h*clock h i) * strength v * H := by
        have := clock_nonneg h i
        positivity
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn i),← Finset.sum_mul,
        ← Finset.sum_mul,← Finset.mul_sum]
      change _ ≤ ENNReal.ofReal (_ * H)
      gcongr
      exact sum_clock hh j

lemma pair (hv : IsRepulsive v) (hL : 20*s < L) (hs : 0 < s)
    (hh : 0 < h) (hB : 1 ≤ B) (hd : s^2/B ≤ (j+1:ℝ)*h) (hz : 0 < ζ)
    (hr : ∀ x, ζ/2 < ‖x‖ → v x = 0) (m : ℕ)
    (ha : ‖z-a‖ ≤ 6*s) (ha' : ‖z'-a'‖ ≤ 6*s)
    (hx : ζ < torusNorm L (a-a')) (hy : ζ < torusNorm L (z-z')) :
    armIntegral h a z (fun w : Path j => armIntegral h a' z' fun w' =>
      {w' : Path j | Confined (10*s) w ∧ Confined (10*s) w'}.indicator (fun w' =>
        ENNReal.ofReal (1 - Real.exp (-legEnergy v L h m w w'))) w') ≤
      ENNReal.ofReal ((2 * (scale B ζ * (4*√((j+1:ℝ)*h)) * strength v)) *
        (heat ((j+1:ℝ)*h) (z-a) * heat ((j+1:ℝ)*h) (z'-a'))) := by
  let p := scale B ζ * (4*√((j+1:ℝ)*h)) * strength v
  let H := heat ((j+1:ℝ)*h) (z-a)
  let H' := heat ((j+1:ℝ)*h) (z'-a')
  have hH : 0 ≤ H := Unfold.heat_nonneg (by positivity) _
  have hH' : 0 ≤ H' := Unfold.heat_nonneg (by positivity) _
  have hp : 0 ≤ p := by
    have : 0 ≤ strength v := ENNReal.toReal_nonneg
    unfold p scale; positivity
  calc
    _ ≤ armIntegral h a z (fun w : Path j =>
        armIntegral h a' z' (cost v L s h ζ a z w) + ENNReal.ofReal (p*H')) := by
      refine armIntegral_mono ?_
      filter_upwards [ae_startLegs a j] with w hw
      have hm : Measurable (fun w' : Path j => cost v L s h ζ a' z' w' w) :=
        (meas_cost hv.measurable L s h ζ a' z').comp
          (f:=fun y : Path j => (y,w)) (by fun_prop)
      refine le_trans ?_ (add_le_add le_rfl (cost_bound hv hL hs hh hB hd ha' hz w))
      rw [← armIntegral_add _ _ _ hm]
      refine armIntegral_mono ?_
      filter_upwards [ae_startLegs a' j] with w' hw'
      exact defect_le hv hr hx hy hh hw hw' m s
    _ ≤ ENNReal.ofReal H' * ENNReal.ofReal (p*H) +
        ENNReal.ofReal H * ENNReal.ofReal (p*H') := by
      rw [armIntegral_add _ _ _ measurable_const,armIntegral_const hh,
        armIntegral_comm (f:=cost (j:=j) v L s h ζ a z)
          a a' z z' (meas_cost hv.measurable L s h ζ a z)]
      refine add_le_add ?_ le_rfl
      change _ ≤ ENNReal.ofReal (heat ((j+1:ℝ)*h) (z'-a')) * _
      rw [← armIntegral_const hh]
      exact Survive.armIntegral_mono _ _ _ fun w' => cost_bound hv hL hs hh hB hd ha hz w'
    _ = ENNReal.ofReal ((2*p)*(H*H')) := by
      rw [← ENNReal.ofReal_mul hH',← ENNReal.ofReal_mul hH,← ENNReal.ofReal_add
        (by positivity) (by positivity)]
      ring_nf

end Bulk.Gap

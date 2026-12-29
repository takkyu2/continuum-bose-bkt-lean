-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Pointwise version of the estimate in SurviveIsPiece, extended to the cost of one obstacle.
module

public import Bulk.TurnMatrix
public import Bulk.ChoiceTorus

/-! # The cost of avoiding one middle point is cubic in the guard radius -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn

open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j : ℕ} {X : Par} {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j} {q H : ℝ}

lemma Good.heat_bound (h : Good X H j) (i : Fin n) (z : Space) :
    law X G T A B y ω i z ≤ ENNReal.ofReal (heat ((j+1)*X.h) (z-A i)) := by
  have h0 := h.time_pos
  have hpi := Real.pi_pos
  unfold law
  split_ifs
  · refine (mul_le_mul_right (armPair_le h.toScales i z) _).trans ?_
    rw [mul_left_comm]
    refine mul_le_of_le_one_right' ?_
    unfold Survive.unit
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one]
    calc _ ≤ (4 * Real.pi * ((j + 1) * X.h)) ^ (3/2:ℝ) *
        (4 * Real.pi * ((j + 1) * X.h)) ^ (-(3/2:ℝ)) :=
          mul_le_mul_of_nonneg_left (Unfold.heat_le h0 _) (by positivity)
      _ = 1 := by rw [Real.rpow_neg (by positivity),mul_inv_cancel₀ (by positivity)]
  · exact zero_le

lemma Room.law_le (h : Good X H j) (hr : Room X H) (i : Fin n) (z : Space) :
    law X G T A B y ω i z ≤ ENNReal.ofReal ((4*Real.pi*(1/H))^(-(3/2:ℝ))) := by
  have hH := zero_lt_one.trans_le h.bound
  have hs : 1/H ≤ (j+1)*X.h :=
    le_trans (div_le_div_of_nonneg_right (one_le_pow₀ hr.side) hH.le) h.time_lower
  refine (h.heat_bound i z).trans (ENNReal.ofReal_le_ofReal
    ((Unfold.heat_le h.time_pos _).trans ?_))
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)

lemma Room.volume_bound (hr : Room X H) (a x : Space) :
    volume {z : Space | ‖z-a‖ ≤ 6*X.s ∧ torusNorm X.L (x-z) ≤ X.r₀} ≤
      ENNReal.ofReal (64*X.r₀^3) := by
  let b := a - WithLp.toLp 2 (fun _ : Fin 3 => 6*X.s)
  have hL := hr.wide
  have hs := hr.side
  refine le_trans (measure_mono ?_) (Choice.volume_near_le (by linarith : 0 < X.L) hr.positive b x)
  intro z hz
  refine ⟨fun i => ?_,by rw [Choice.torusNorm_sub_comm];exact hz.2⟩
  have hi := (PiLp.norm_apply_le (z-a) i).trans hz.1
  simp only [b,PiLp.sub_apply,Real.norm_eq_abs,abs_le] at hi ⊢
  exact ⟨by linarith,by linarith⟩

lemma Room.loss_nn (hr : Room X H) (h : Good X H j) : 0 ≤ loss H X.r₀ := by
  have := hr.positive
  have := h.bound
  unfold loss
  positivity

lemma Room.charge (hr : Room X H) (h : Good X H j) (i : Fin n) (x : Space) :
    (volume.withDensity (law X G T A B y ω i))
      ({z : Space | ‖z - A i‖ ≤ 6*X.s} \ {z | X.r₀ < torusNorm X.L (x-z)}) ≤
      ENNReal.ofReal (loss H X.r₀) := by
  have hm : MeasurableSet {z : Space | ‖z - A i‖ ≤ 6*X.s} :=
    measurableSet_le (by fun_prop) measurable_const
  have hs : MeasurableSet {z | X.r₀ < torusNorm X.L (x-z)} :=
    measurableSet_lt measurable_const ((Choice.measurable_torusNorm X.L).comp (by fun_prop))
  have := h.bound
  rw [withDensity_apply _ (hm.diff hs), loss, ENNReal.ofReal_mul (by positivity)]
  refine le_trans (setLIntegral_mono' (hm.diff hs) fun z _ => hr.law_le h i z) ?_
  rw [setLIntegral_const]
  refine mul_le_mul_right (le_trans (measure_mono ?_) (hr.volume_bound (A i) x)) _
  exact fun _ ha => ⟨ha.1,le_of_not_gt ha.2⟩

lemma Room.near (hr : Room X H) {a b x z : Space}
    (hx : ‖x-a‖ ≤ 6*X.s) (hz : ‖z-b‖ ≤ 6*X.s) (hc : torusNorm X.L (x-z) ≤ X.r₀) :
    torusNorm X.L (a-b) ≤ 50*X.s := by
  rw [show a-b = (x-z) + (-(x-a)+(z-b)) by abel]
  refine (Choice.torusNorm_triangle _ _ _).trans ?_
  have ht := norm_add_le (-(x-a)) (z-b)
  rw [norm_neg] at ht
  linarith [hr.small,hr.side]

end Bulk.Turn

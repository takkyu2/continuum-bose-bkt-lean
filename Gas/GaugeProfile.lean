module

public import Gas.GaugeRatio
import BoseGas2D.Gas.GridUpperBoxes

/-! # The logarithmic profile, scaled after its field estimate -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Gauge

variable {v : ℝ → ℝ≥0∞} {L T a θ ρ D S G F : ℝ} {f : Plane → ℝ} {k m n : ℕ}

lemma price {t : ℝ} (ht : 0 ≤ t) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hG : θ * G ≤ 1)
    (hF : 1/30*t-30*(1/30) ≤ F) :
    θ^2 * (G * (1+(1/30)^2*t)) - θ/2*F ≤ 2 + t * (-(θ/120)) := by
  have hh : θ^2 * G ≤ θ := by nlinarith [mul_le_mul_of_nonneg_left hG hθ.le]
  have h := mul_le_mul_of_nonneg_right hh (show 0 ≤ 1+(1/30)^2*t by positivity)
  have h' := mul_le_mul_of_nonneg_left hF hθ.le
  linarith [mul_nonneg hθ.le ht]

theorem decay [NeZero k] (hL : 0 < L) (hs : L / k ≤ S)
    (hρ : 0 < ρ) (hD : 0 < D) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hG : θ * G ≤ 1)
    (x z : Plane) (c d : Fin 2 → ZMod k) (hc : boxOf L k x = c) (hd : boxOf L k (x+z) = d)
    (hF : 1/30*Real.log (1+boxDist c d)-30*(1/30) ≤ F) :
    (16*D+32) * ρ *
      Real.exp (θ^2 * (G * (1+(1/30)^2*Real.log (1+boxDist c d))) - θ/2*F) ≤
    ((16*D+32) * Real.exp 2 * (1+2*S)) * ρ * (1+torusNorm L z)^(-(θ/120)) := by
  have ht := Real.log_nonneg (show (1:ℝ) ≤ 1+boxDist c d by simp)
  have h := GridUpper.rpow_boxDist_le_torusNorm (ν := θ/120) (by positivity)
    (by linarith) hL hs x z
  rw [hc,hd,Real.rpow_def_of_pos (by positivity : (0:ℝ) < 1+boxDist c d)] at h
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (price ht hθ hθ1 hG hF))
    (by positivity : 0 ≤ (16*D+32) * ρ)) ?_
  rw [Real.exp_add]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    (by positivity)) ?_
  exact le_of_eq (by ring)

end BoseGas2D.Gas.Gauge

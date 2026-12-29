module

public import BoseGas2D.Gas.CountBoundMean
import BoseGas2D.Gas.Slab

/-! # Controlling a local second moment from two slab costs -/

public section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.CountBound

lemma square_price {a x X Y : ℝ} (hx : 0 ≤ x) (h : x/2 ≤ X ∨ x/2 ≤ Y) :
    x ^ 2 ≤ (4*a)^2 + 64 * Real.exp (-a) * (Real.exp X + Real.exp Y) := by
  by_cases he : x ≤ 4*a
  · exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  have h1 : x^2 ≤ 64 * Real.exp (x/4) := by
    have hp : x/8 ≤ Real.exp (x/8) := by linarith [Real.add_one_le_exp (x/8)]
    have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ x/8) hp 2
    rw [sq (Real.exp _),← Real.exp_add,show x/8+x/8=x/4 by ring] at h2
    linarith
  refine h1.trans (le_add_of_nonneg_of_le (sq_nonneg _) ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_add,← Real.exp_add,← Real.exp_add]
  rcases h with h|h
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (Real.exp_le_exp.mpr (by linarith))

lemma mean_sq {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {m n j : ℕ} {x X Y : Legs n j → ℝ} (hx : ∀ w, 0 ≤ x w) (hX : Measurable X)
    (h : ∀ w, x w / 2 ≤ X w ∨ x w / 2 ≤ Y w) {a b c : ℝ} (hb : b ≤ a) (hc : c ≤ a)
    (h1 : gridMean v L T m (fun w => ENNReal.ofReal (Real.exp (X w))) ≤ ENNReal.ofReal (2 * Real.exp b))
    (h2 : gridMean v L T m (fun w => ENNReal.ofReal (Real.exp (Y w))) ≤ ENNReal.ofReal (2 * Real.exp c)) :
    gridMean v L T m (fun w => ENNReal.ofReal ((x w)^2)) ≤ ENNReal.ofReal ((4*a)^2+256) := by
  let Z (t : ℝ) := ENNReal.ofReal (Real.exp t)
  have hle (w : Legs n j) : ENNReal.ofReal ((x w)^2) ≤
      ENNReal.ofReal ((4*a)^2) * 1 + ENNReal.ofReal (64 * Real.exp (-a)) * (Z (X w) + Z (Y w)) := by
    unfold Z
    rw [mul_one,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (square_price (hx w) (h w))
  have hZX : Measurable (fun w => Z (X w)) := (Real.measurable_exp.comp hX).ennreal_ofReal
  refine (gridMean_mono hle).trans ?_
  rw [gridMean_add hv.measurable hL hT measurable_const,
    gridMean_const_mul ENNReal.ofReal_ne_top,gridMean_one hv hL hT,
    gridMean_const_mul ENNReal.ofReal_ne_top,gridMean_add hv.measurable hL hT hZX,mul_one]
  refine le_trans (add_le_add_right (mul_le_mul_right (add_le_add h1 h2) _) _) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (add_le_add_right ?_ _)
  calc _ ≤ 64 * Real.exp (-a) * (2*Real.exp a+2*Real.exp a) := by gcongr
    _ = _ := by rw [Real.exp_neg]; field_simp; ring

end BoseGas2D.Gas.CountBound

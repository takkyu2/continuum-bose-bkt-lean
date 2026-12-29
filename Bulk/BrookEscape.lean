module

public import Bulk.BrookPath
public import Bulk.DilateHeat

/-! # A uniform suppression of the return density following a distant excursion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}

lemma peak_pos (ht : 0 < t) : 0 < heat t 0 := by rw [heat_zero];positivity

lemma peak_drop (hs : 0 < s) (hst : s ≤ t) : heat t 0 ≤ heat s 0 := by
  rw [heat_zero,heat_zero]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)

lemma peak_val (hs : 0 < s) (ht : 0 < t) :
    heat (t*s) 0 = heat t 0/(√s)^3 := by
  have he := Dilate.heat_scaled (Real.sqrt_pos.mpr hs) ht.le (0:Space)
  rw [Real.sq_sqrt hs.le,smul_zero,mul_comm s,inv_mul_eq_div] at he
  exact he

lemma escape (hs : 0 < s) (hst : s ≤ t) (hy : 4*√t ≤ ‖y‖) :
    heat s y ≤ heat t 0/2 := by
  have ht := hs.trans_le hst
  let b := √(t/s)
  have hb : 1 ≤ b := Real.one_le_sqrt.mpr ((one_le_div hs).mpr hst)
  have hp := zero_lt_one.trans_le hb
  have he : b^2 = t/s := Real.sq_sqrt (by positivity)
  have h₀ : heat t 0 = (b^3)⁻¹ * (4*Real.pi*s)^(-(3/2:ℝ)) := by
    have h := Dilate.heat_scaled hp hs.le (0:Space)
    rwa [he,div_mul_cancel₀ _ hs.ne',smul_zero,heat_zero s] at h
  have hh : 2*b^3 ≤ Real.exp (‖y‖^2/(4*s)) := by
    have hx : 2*b^2 ≤ ‖y‖^2/(4*s)/2 := by
      rw [he]
      have h := pow_le_pow_left₀ (by positivity) hy 2
      rw [mul_pow,Real.sq_sqrt ht.le] at h
      field_simp;linarith
    rw [show Real.exp (‖y‖^2/(4*s)) = Real.exp (‖y‖^2/(4*s)/2)^2 by
      rw [sq (Real.exp _),← Real.exp_add,add_halves]]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ 2*b^2)
      (hx.trans (by linarith [Real.add_one_le_exp (‖y‖^2/(4*s)/2)])) 2)
    nlinarith [pow_le_pow_right₀ hb (show 3 ≤ (4:ℕ) by decide),pow_nonneg hp.le 4]
  rw [h₀,heat,neg_div,Real.exp_neg,inv_mul_eq_div,← div_eq_mul_inv]
  rw [div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

end Bulk.Brook

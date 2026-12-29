module

public import Bulk.ShoalMove

/-! # A distance-weighted comparison between two Gaussian scales -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

def factor (t : ℝ) (x : Space) := Real.exp (-‖x‖^2/(4*t))

lemma first_tail (ht : 0 < t) (q y : Space) :
    ‖y‖ * Bulk.heat t y ≤ 2*‖q‖ * Bulk.heat t y +
      (64*√t * factor t q) * Bulk.heat (4*t) y := by
  have h₁ := Unfold.heat_nonneg ht y
  have h₂ := Unfold.heat_nonneg (show 0 < 2*t by positivity) y
  have h₃ := Unfold.heat_nonneg (show 0 < 4*t by positivity) y
  have hf : 0 ≤ factor t q := (Real.exp_pos _).le
  rcases le_total ‖y‖ (2*‖q‖) with h|h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h h₁) (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hr : ‖q‖^2/(4*t) ≤ ‖y‖^2/(8*(2*t)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h 2) ht.le]
  have hw := FreePaths.heat_wider (show 0 < 2*t by positivity) y
  rw [show 2*(2*t)=4*t by ring] at hw
  have hb : Bulk.heat (2*t) y ≤ 4 * Bulk.heat (4*t) y * factor t q := by
    unfold factor
    rw [neg_div,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr) h₂).trans hw
  linarith [movement ht y,mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg t)]

def multiplier := 8 * ((4*Real.pi)^(3/2:ℝ))

lemma mult_pos : 0 < multiplier := by unfold multiplier;positivity

lemma free_comp (ht : 0 < t) (hL : √t ≤ L) (q : Space) :
    ENNReal.ofReal (factor t q) * pheat L (4*t) q ≤
      ENNReal.ofReal multiplier * pheat L t q := by
  have hs := Real.sqrt_pos.mpr ht
  have hl := hs.trans_le hL
  have ha : ENNReal.ofReal (Bulk.heat t q) ≤ pheat L t q := by
    simpa only [pheat,period_zero,add_zero] using
      ENNReal.le_tsum (f:=fun u => ENNReal.ofReal (Bulk.heat t (q+period L u))) 0
  have hb := (pheat_le_zero hl (show 0 < 4*t by positivity) q).trans
    (price_trace hl ht (by linarith))
  refine le_trans (mul_le_mul_right hb _) (le_trans ?_ (mul_le_mul_right ha _))
  have he : 1/L^3 ≤ thermal (1/t) := by
    have hx := one_div_le_one_div_of_le (pow_pos hs 3) (pow_le_pow_left₀ hs.le hL 3)
    refine hx.trans_eq ?_
    rw [thermal,one_div,one_div,Real.inv_rpow ht.le,Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast ht.le]
    norm_num
  have hf : 0 ≤ factor t q := (Real.exp_pos _).le
  rw [← ENNReal.ofReal_mul hf,← ENNReal.ofReal_mul mult_pos.le]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (show 4*heatPrice t L ≤ 8*thermal (1/t)
      by unfold heatPrice;linarith) hf).trans_eq ?_
  rw [Bulk.heat,Real.mul_rpow (by positivity) ht.le,Real.rpow_neg (by positivity : 0 ≤ 4*Real.pi),
    Real.rpow_neg ht.le,thermal,one_div,Real.inv_rpow ht.le]
  unfold factor multiplier
  have hu : 0 < (4*Real.pi)^(3/2:ℝ) := by positivity
  field_simp

end Bulk.Shoal

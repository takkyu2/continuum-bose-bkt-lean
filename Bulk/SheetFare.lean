module

public import Bulk.ShiftFare
public import Bulk.SheetCode

/-! # Planar normalization of the Gaussian weight -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open Bulk.RelayShift (alpha alpha_pos localMass)
variable {m : ℕ} {a G L r : ℝ}

def fare (a G L r : ℝ) :=
  (3*Real.sqrt L)^2 * Real.exp (12*((2+G)^2+r^2/L)/a)

lemma sufficient (hL : 0 < L) (ha : 0 < a) (hm : a*L ≤ m) (hm' : (m:ℝ) ≤ L) :
    alpha^2 ≤ localMass m ((2+G)*Real.sqrt L + r) ^ 2 * fare a G L r := by
  let U := (2+G)*Real.sqrt L + r
  have hm0 : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm
  have hal : alpha ≤ 1 := by
    unfold alpha
    linarith [Real.exp_le_one_iff.mpr (by norm_num : (-2:ℝ) ≤ 0)]
  have hα : alpha^2 ≤ 1 := pow_le_one₀ alpha_pos.le hal
  refine hα.trans ?_
  have hx := Bulk.RelayShift.exponent (G:=G) (r:=r) hL ha hm
  have he : 1 ≤ Real.exp (-(2*U^2/m))^2 * Real.exp (12*((2+G)^2+r^2/L)/a) := by
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.one_le_exp_iff]
    norm_num
    unfold U
    linarith [show 0 ≤ 2*((2+G)*Real.sqrt L + r)^2/m by positivity]
  have hr : 1 ≤ (1/(3*Real.sqrt m))^2 * (3*Real.sqrt L)^2 := by
    rw [← mul_pow,one_div,← div_eq_inv_mul]
    exact one_le_pow₀ ((one_le_div (by positivity)).mpr (by gcongr))
  unfold localMass fare
  rw [mul_pow,mul_mul_mul_comm]
  exact one_le_mul_of_one_le_of_one_le hr he

end BoseGas2D.Gas.Sheet

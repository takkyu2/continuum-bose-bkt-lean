module

public import Bulk.ShiftScale

/-! # Paying for the target using a grid-independent Gaussian factor -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open Finset Classical
variable {R k m : ℕ} {s F a G L U r : ℝ} {w : Fin 3 → ℤ}

def fare (a G L r : ℝ) :=
  (3*Real.sqrt L)^3 * Real.exp (12*((2+G)^2+r^2/L)/a)

lemma exponent (hL : 0 < L) (ha : 0 < a) (hm : a*L ≤ m) :
    3*(2*((2+G)*Real.sqrt L + r)^2/m) ≤ 12*((2+G)^2+r^2/L)/a := by
  have hm' : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hm) (by norm_num : (0:ℝ) ≤ 3))
  have he : ((2+G)*Real.sqrt L)^2 = (2+G)^2 * L := by rw [mul_pow,Real.sq_sqrt hL.le]
  have hx : ((2+G)*Real.sqrt L + r)^2 ≤ 2*((2+G)^2*L+r^2) := by
    linarith only [he,sq_nonneg ((2+G)*Real.sqrt L - r)]
  field_simp
  linarith

lemma sufficient (hL : 0 < L) (ha : 0 < a) (hm : a*L ≤ m) (hm' : (m:ℝ) ≤ L) :
    alpha^3 ≤ localMass m ((2+G)*Real.sqrt L + r) ^ 3 * fare a G L r := by
  let U := (2+G)*Real.sqrt L + r
  have hm0 : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm
  have hal : alpha ≤ 1 := by
    unfold alpha
    linarith [Real.exp_le_one_iff.mpr (by norm_num : (-2:ℝ) ≤ 0)]
  have hα : alpha^3 ≤ 1 := pow_le_one₀ alpha_pos.le hal
  refine hα.trans ?_
  have hx := exponent (G:=G) (r:=r) hL ha hm
  have he : 1 ≤ Real.exp (-(2*U^2/m))^3 * Real.exp (12*((2+G)^2+r^2/L)/a) := by
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.one_le_exp_iff]
    norm_num
    unfold U
    linarith
  have hr : 1 ≤ (1/(3*Real.sqrt m))^3 * (3*Real.sqrt L)^3 := by
    rw [← mul_pow,one_div,← div_eq_inv_mul]
    exact one_le_pow₀ ((one_le_div (by positivity)).mpr (by gcongr))
  unfold localMass fare
  rw [mul_pow,mul_mul_mul_comm]
  exact one_le_mul_of_one_le_of_one_le hr he

end Bulk.RelayShift

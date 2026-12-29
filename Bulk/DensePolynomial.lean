module

public import Bulk.DenseReturn
public import Bulk.ThickRatio

/-! # Amortization of the prefactor on a block of order the fourth root of density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

variable {z : ℝ} {k : ℕ}

lemma poly (hu : 0 < u) (hz : 0 < z) (hb : 10321920*u^7 ≤ z) :
    2048*z^6 ≤ Real.exp (z/u) := by
  refine le_trans ?_ (Real.pow_div_factorial_le_exp (z/u) (by positivity) 7)
  norm_num [Nat.factorial]
  field_simp
  linarith

lemma cost (hu : 0 < u) (hT : 0 < T) (htu : T ≤ u)
    (hz : 1 ≤ z) (hb : 10321920*u^7 ≤ z) (hk : 1 ≤ k) (hkz : (k:ℝ) ≤ z) :
    Soft.cycleCost (z^4) T k ≤ Real.exp (131/T*k + z/T) := by
  have hp := thermal_pos hT
  have hz0 := one_pos.trans_le hz
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hβ : 1 / T + 1 ≤ Real.exp (1 / T) := Real.add_one_le_exp _
  have hbase : 1 ≤ 4 * 4 * (z * (1/T + 1)) := by
    have hx : 1 ≤ 1/T + 1 := by linarith [one_div_pos.mpr hT]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_mul_of_one_le_of_one_le hz hx)
  have hpow : (4 * Real.pi * (k * (1/T))) ^ (3/2:ℝ) ≤ (4 * 4 * (z * (1/T + 1)))^2 := by
    refine (Real.rpow_le_rpow (by positivity)
      (show 4 * Real.pi * (k * (1/T)) ≤ 4 * 4 * (z * (1/T + 1)) by gcongr <;> linarith [Real.pi_lt_four])
      (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
  calc
    Soft.cycleCost (z^4) T k ≤ (4 * 4 * (z * (1/T + 1)))^2 * 8 * z^4 * Real.exp (129 * k / T) := by
      unfold Soft.cycleCost; gcongr
    _ = 2048 * z ^ 6 * (1 / T + 1) ^ 2 * Real.exp (129 * k / T) := by ring
    _ ≤ Real.exp (z / u) * (Real.exp (1 / T))^2 * Real.exp (129 * k / T) := by
      have := poly hu hz0 hb
      gcongr
    _ ≤ _ := by
      rw [sq,← Real.exp_add,← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left htu hz0.le, mul_le_mul_of_nonneg_right hk1 hu.le]

end Bulk.Dense

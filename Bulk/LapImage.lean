module

public import Bulk.LapPrice

/-! # Summing the image bound for one length -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lap

open MeasureTheory Filter Topology Set Limit Tag
open BoseGas2D.Gas (pairSum part orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T ρ D A : ℝ} {n : ℕ}

open Classical

def penalty (L q : ℝ) (k : ℕ) (w : Fin 3 → ℤ) : ℝ≥0∞ :=
  if breach L q k w then 1 else 0

def factor (T : ℝ) : ℝ := enlarge * prefactor T

lemma factor_pos (hT : 0 < T) : 0 < factor T := mul_pos enlarge_pos (prefactor_pos hT)

lemma one_image (hA : 0 < A) (hD : 0 < D) (hT : 0 < T) (hL : 0 < L)
    {k : ℕ} (hk : 0 < k) (w : Fin 3 → ℤ) :
    (penalty L (speed (max 0 (Real.log A)) D T) k w *
      ENNReal.ofReal (heat (k*(1/T)) (period L w))) * ENNReal.ofReal (A^k) ≤
    ENNReal.ofReal (enlarge * Real.exp (-(D*L) - k)) *
      ENNReal.ofReal (heat (2*(k*(1/T))) (0+period L w)) := by
  rw [penalty,zero_add]
  split
  · rename_i hb
    rw [one_mul,← ENNReal.ofReal_mul (LoopBounds.heat_nonneg (by positivity) _),
      ← ENNReal.ofReal_mul (mul_nonneg enlarge_pos.le (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (expense hA hD hT hL hk hb)
  simp

theorem sum_image (hA : 0 < A) (hD : 0 < D) (hT : 0 < T) (hL : max 1 (Real.sqrt (1/T)) ≤ L)
    {k : ℕ} (hk : 0 < k) :
    (∑' w : Fin 3 → ℤ, penalty L (speed (max 0 (Real.log A)) D T) k w *
      ENNReal.ofReal (heat (k*(1/T)) (period L w))) * ENNReal.ofReal (A^k) ≤
    ENNReal.ofReal (factor T * Real.exp (-(D*L) - k)) := by
  have hl := one_pos.trans_le ((le_max_left _ _).trans hL)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht : 1/T ≤ 2*(k*(1/T)) :=
    (le_mul_of_one_le_left (by positivity) hk1).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  rw [← ENNReal.tsum_mul_right]
  refine (ENNReal.tsum_le_tsum (one_image hA hD hT hl hk)).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (heat_bound hL hT ht) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg enlarge_pos.le (Real.exp_pos _).le),factor,mul_right_comm]

end Bulk.Lap

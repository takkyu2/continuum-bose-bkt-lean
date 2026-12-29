module

public import Gas.HighMask
public import Gas.ScaledCut

/-! # Controlling the angular error by the reciprocal squared particle number -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Phase

open MeasureTheory Finset Planar Sparse Rates Filter
open scoped ENNReal

lemma residue_cap {ρ D s ξ N : ℝ} {b k : ℕ} (hD : 0 < D) (hξ : 0 < ξ)
    (hs : 1 ≤ s) (hsD : s ≤ D) (hk : 1 ≤ k) (hb : 1 ≤ b)
    (hbρ : ξ * ρ / 4 ≤ (b:ℝ)) (hD' : 16 * D^2 / ξ ≤ (b:ℝ))
    (hN : 1 ≤ N) (hn : N ≤ 2 * ρ * (k*s)^2) :
    2 * residue b k ≤ Real.exp (-Real.log (N^2)) := by
  have hN0 := one_pos.trans_le hN
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast hb
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 := one_pos.trans_le hk1
  have hρ : ρ ≤ 4*b/ξ := by rw [le_div_iff₀ hξ];linarith
  have h : 2*N ≤ (b:ℝ)^2 * (k:ℝ)^4 := by
    calc
      _ ≤ 2 * (2 * (4*b/ξ) * (k*s)^2) :=
        mul_le_mul_of_nonneg_left (hn.trans (by gcongr)) (by norm_num)
      _ ≤ 2 * (2 * (4*b/ξ) * (k*D)^2) := by have := one_pos.trans_le hs;gcongr
      _ = 16 * D^2 / ξ * (b*k^2) := by ring
      _ ≤ b * ((b:ℝ)*k^4) :=
        mul_le_mul hD' (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hk1 (by norm_num : 2 ≤ (4:ℕ))) hb0.le) (by positivity) hb0.le
      _ = _ := by ring
  have h' := pow_le_pow_left₀ (by positivity) h 2
  rw [Real.exp_neg,Real.exp_log (by positivity)]
  unfold residue Rates.step
  rw [inv_pow,inv_pow,← mul_inv,← div_eq_mul_inv,← one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [sq_nonneg N]

end BoseGas2D.Gas.Phase

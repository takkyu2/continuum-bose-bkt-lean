module

public import Mathlib

/-!
# A finite recursion with many possible return times

The initial segment only uses the one-step estimate. Beyond the cutoff the
weights of a whole block of earlier terms sum to at least one after tilting.
-/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace BoseGas2D.Gas.Disk

def headCost (q c : ℝ) (B : ℕ) : ℝ := (max 1 (q * Real.exp c)) ^ B

theorem headCost_pos (q c : ℝ) (B : ℕ) : 0 < headCost q c B := by
  unfold headCost; positivity

theorem head_bound {c q : ℝ} {i B : ℕ} (hq : 0 < q) (hi : i ≤ B) :
    q ^ i ≤ headCost q c B * Real.exp (-c * i) := by
  have h : (q * Real.exp c) ^ i ≤ headCost q c B := by
    unfold headCost
    exact (pow_le_pow_left₀ (by positivity) (le_max_right 1 _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hi)
  rw [mul_pow, ← Real.exp_nat_mul, mul_comm (i : ℝ)] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h

theorem renewal_ratio {P : ℕ → ℝ≥0∞} {a : ℕ → ℝ} {c q : ℝ} {B N : ℕ}
    (hq : 0 < q) (ha : ∀ k ∈ Finset.Icc 1 B, 0 ≤ a k)
    (hmass : 1 ≤ ∑ k ∈ Finset.Icc 1 B, a k * Real.exp (-c * k))
    (hrec : ∀ m ≤ N, B ≤ m → ∑ k ∈ Finset.Icc 1 B, ENNReal.ofReal (a k) * P (m - k) ≤ P m)
    (hhead : ∀ m ≤ N, ∀ i ≤ m, P (m - i) ≤ ENNReal.ofReal (q ^ i) * P m)
    (i : ℕ) :
    ∀ m ≤ N, i ≤ m → P (m - i) ≤ ENNReal.ofReal (headCost q c B * Real.exp (-c * i)) * P m := by
  let C := headCost q c B
  have hC : 0 < C := headCost_pos _ _ _
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro m hm hi
    by_cases h : i ≤ B
    · exact (hhead m hm i hi).trans (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (head_bound hq h)) _)
    have he : (1 : ℝ≥0∞) ≤ ∑ k ∈ Finset.Icc 1 B,
        ENNReal.ofReal (a k * Real.exp (-c * k)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k hk => mul_nonneg (ha k hk) (Real.exp_pos _).le)]
      exact ENNReal.one_le_ofReal.mpr hmass
    refine (le_mul_of_one_le_left (show 0 ≤ P (m - i) from zero_le) he).trans ?_
    refine le_trans ?_ (mul_le_mul_right (hrec m hm (by omega))
      (ENNReal.ofReal (C * Real.exp (-c * i))))
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hkB⟩ := Finset.mem_Icc.mp hk
    have hh := ih (i - k) (by omega) (m - k) (by omega) (by omega)
    rw [show m - k - (i - k) = m - i by omega] at hh
    refine (mul_le_mul_right hh _).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (ha k hk) (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.exp_pos _).le)]
    have hE : Real.exp (-c * k) * Real.exp (-c * ((i - k : ℕ) : ℝ)) = Real.exp (-c * i) := by
      rw [← Real.exp_add, Nat.cast_sub (by omega : k ≤ i)]
      congr 1
      ring
    change ENNReal.ofReal (a k * Real.exp (-c * k) * (C * _)) * _ = _
    rw [← hE]
    congr 2
    ring

end BoseGas2D.Gas.Disk

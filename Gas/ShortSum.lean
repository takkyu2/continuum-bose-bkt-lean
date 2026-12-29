module

public import Gas.ShortMark
import BoseGas2D.Gas.ChainSums

/-! # Paying a fixed cost per removed label against the heat of a winding loop -/

public section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Record

variable {T A b L : ℝ}

lemma cutoff_power (hA : 0 < A) (hb : 0 < b) (hL : 0 < L) {k : ℕ}
    (hk : (k:ℝ) ≤ (b/2/(A+1))*L) :
    A^k ≤ Real.exp (b/2*L) * Real.exp (-1*k) := by
  have hh : A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
  refine (pow_le_pow_left₀ hA.le hh k).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hk (show 0 ≤ A+1 by positivity)
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : A+1 ≠ 0)] at h
  linarith

theorem short_sum (hT : 0 < T) (hA : 0 < A) :
    ∃ ε C c : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧ ∀ L, 1 ≤ L → ∀ n : ℕ,
      (∑ k ∈ Finset.range (n+1), trunc (ε*L) (k+1) *
        ENNReal.ofReal (L^2 * massSq L T (k+1) * A^(k+1))) ≤
      ENNReal.ofReal (C * Real.exp (-c*L)) := by
  obtain ⟨C,b,hC,hb,h⟩ := exists_winding_sum_le (one_div_pos.mpr hT) one_pos
  let ε := b/2/(A+1)
  refine ⟨ε,C,b/2,by unfold ε; positivity,hC,half_pos hb,fun L hL n => ?_⟩
  have hL0 := one_pos.trans_le hL
  let P (k : ℕ) := Real.exp (-1*k) * massSq L T k
  have hP (k : ℕ) : 0 ≤ P k := mul_nonneg (Real.exp_pos _).le (massSq_nonneg L hT k)
  have hcc : (∑ k ∈ Finset.range (n+1), P (k+1)) = ∑ k ∈ Finset.Icc 1 (n+1), P k := by
    have hs : Finset.Icc 1 (n+1) = Finset.Ico (0+1) (n+1+1) := by
      ext k; simp only [Finset.mem_Icc,Finset.mem_Ico]; omega
    rw [hs,Finset.range_eq_Ico,← Finset.sum_Ico_add']
  have hS : 0 ≤ ∑ k ∈ Finset.Icc 1 (n+1), P k := Finset.sum_nonneg fun k _ => hP k
  have hr : L^2 * (∑ k ∈ Finset.Icc 1 (n+1), P k) ≤ C * Real.exp (-b*L) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num : 2 ≤ 4)) hS).trans (h L (n+1) hL)
  have hu (k : ℕ) : trunc (ε*L) k * ENNReal.ofReal (L^2 * massSq L T k * A^k) ≤
      ENNReal.ofReal (Real.exp (b/2*L) * (L^2 * P k)) := by
    unfold trunc
    split
    · rename_i hk
      rw [one_mul]
      refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_left
        (cutoff_power hA hb hL0 hk) (mul_nonneg (sq_nonneg _) (massSq_nonneg L hT k))) ?_)
      unfold P
      exact le_of_eq (by ring)
    simp
  refine le_trans (Finset.sum_le_sum fun k _ => hu (k+1)) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (sq_nonneg _) (hP (k+1)))),← Finset.mul_sum,← Finset.mul_sum,hcc]
  refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le) ?_)
  rw [mul_left_comm,← Real.exp_add,show b/2*L + -b*L = -(b/2)*L by ring]

end BoseGas2D.Gas.Record

module

public import Bulk.SurfUpper

/-! # A finite box inequality for the largest occupation at all positive temperatures -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

def realZ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) := (partitionFunction v L T n 0).re

lemma real_source (hL : 0 < L) (hT : 0 < T) (n : ℕ) (s : ℝ) :
    conv (Z 0 L T) (ENNReal.ofReal (Real.exp s)) n =
      ENNReal.ofReal (∑ k ∈ range (n+1), Real.exp (s*k) * realZ 0 L T (n-k)) := by
  have hz : ∀ k, 0 < realZ 0 L T k := Tag.partition_pos Warm.zero_legal hL hT
  rw [conv, ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (Real.exp_pos _).le (hz _).le)]
  refine sum_congr rfl fun k _ => ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le,mul_comm s,Real.exp_nat_mul,
    ENNReal.ofReal_pow (Real.exp_pos _).le]
  rfl

theorem finite (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hs : 0 ≤ s) (n : ℕ) :
    Real.exp (s*spatialMoment v L T n 0) * realZ v L T (n+1) ≤
      ∑ k ∈ range (n+1+1), Real.exp (s*k) * realZ 0 L T (n+1-k) := by
  have h := (occupation_le hv hL hT hs n).trans (dominate hv hT L _ _)
  rw [source_ideal hL hT] at h
  have hu := h.trans (ideal_upper hL hT hs (n+1))
  rw [real_source hL hT,Z,← ENNReal.ofReal_mul (Real.exp_pos _).le] at hu
  apply (ENNReal.ofReal_le_ofReal_iff _).mp hu
  exact sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le
    (Tag.partition_pos Warm.zero_legal hL hT _).le

end Bulk.Surf

module

public import Bulk.SurfLoop
public import Bulk.SurfConv

/-! # The ideal source is bounded by a convolution of canonical partitions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

lemma bare (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    ideal L (1/T) 0 n = Z 0 L T n := by
  rw [ideal,← source_ideal hL hT,source,poly,sum_eq_single ∅]
  · rw [card_empty,pow_zero,one_mul,coeff_empty Warm.zero_legal hL hT]
  · intro A _ hA
    simp [bonus,hA]
  · simp

lemma ideal_eq (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    n * Z 0 L T n = ∑ k ∈ Icc 1 n, regular L (1/T) k * Z 0 L T (n-k) := by
  simpa only [bare hL hT,mul_zero,show bonus 0 = 0 by simp [bonus],add_zero]
    using renewal hL (one_div_pos.mpr hT) (le_refl (0:ℝ)) n

lemma ideal_upper (hL : 0 < L) (hT : 0 < T) (hs : 0 ≤ s) (n : ℕ) :
    ideal L (1/T) s n ≤ conv (Z 0 L T) (ENNReal.ofReal (Real.exp s)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rw [conv,zero_add,sum_range_one,pow_zero,one_mul,Nat.sub_zero,← bare hL hT]
      simp only [ideal,canon_zero,le_refl]
    have hz : (n:ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
    apply (ENNReal.mul_le_mul_iff_right hz (ENNReal.natCast_ne_top _)).mp
    rw [renewal hL (one_div_pos.mpr hT) hs,conv_renewal (ideal_eq hL hT)]
    refine sum_le_sum fun k hk => mul_le_mul' (add_le_add_right ?_ _) (ih _ (by
      have := mem_Icc.mp hk;omega))
    rw [← ENNReal.ofReal_pow (by positivity),← Real.exp_nat_mul,bonus]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one)

end Bulk.Surf

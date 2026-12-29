module

public import Bulk.ShoalCost

/-! # The displacement allowance survives doubling of the time -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

lemma mid_dist (ht : 0 < t) (hD : 0 < D) (o p q : Space) :
    2 * (∫⁻ y, walk (spread t t) (center t t p q) y * charge D o y) ≤
      charge D o p + charge D o q + ENNReal.ofReal (32*√t/D) := by
  have he := first_moment (spread_pos ht ht) hD o (center t t p q)
  refine (mul_le_mul_right he _).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · unfold charge
    conv_lhs => lhs; rw [← ENNReal.ofReal_ofNat]
    rw [← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← add_div,← mul_div_assoc]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hD.le)
    have h := (le_div_iff₀ (by positivity)).mp (center_bound ht ht o p q)
    apply le_of_mul_le_mul_left _ ht
    linarith
  · have hs : spread t t ≤ t := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num),← mul_div_assoc]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hD.le)
    linarith [Real.sqrt_le_sqrt hs]

lemma doubles (ht : 0 < t) (hD : 0 < D) (o p q : Space) :
    charge D o p + charge D o q + 2 * ENNReal.ofReal (64*√t/D) +
      2 * (∫⁻ y, walk (spread t t) (center t t p q) y * charge D o y) ≤
      2 * drift D (2*t) o p q := by
  refine (add_le_add le_rfl (mid_dist ht hD o p q)).trans ?_
  have hr : 5*√t ≤ 4*√(2*t) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt (by positivity)]
    linarith
  have he : 2 * ENNReal.ofReal (64*√t/D) + ENNReal.ofReal (32*√t/D) ≤
      2 * ENNReal.ofReal (64*√(2*t)/D) := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← mul_div_assoc,← mul_div_assoc,
      ← add_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) hD.le)
  refine le_trans ?_ (le_trans (add_le_add (le_refl (2*(charge D o p + charge D o q))) he)
    (le_of_eq (by unfold drift;ring)))
  exact le_of_eq (by ring)

end Bulk.Shoal

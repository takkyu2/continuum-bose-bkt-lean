module

public import Bulk.ReefBonus

/-! # Numerical gain from a majority of distinct initial segments -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open Finset
open scoped ENNReal Nat
variable {ι : Type} [DecidableEq ι] {π τ : Perm ι} {i : ι} {n k j : ℕ}

variable [Fintype ι] {K : ℝ≥0∞} {Y f g : ι → ℝ≥0∞} {a b : ℝ}

lemma scale_long (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 4*b ≤ k*a)
    (hm : n ≤ 2*j) : ENNReal.ofReal b * n ≤ (k:ℝ≥0∞)*(ENNReal.ofReal a * j)*ENNReal.ofReal (1/2) := by
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hb,← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hn : (n:ℝ) ≤ 2*j := by exact_mod_cast hm
  linarith [mul_le_mul_of_nonneg_left hn hb,mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg j)]

lemma majority (π : Perm ι) (k : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 4*b ≤ k*a)
    (hm : Fintype.card ι ≤ 2*(longRows π k).card)
    (hK : K ≠ ∞) (he : ∀ i, f i = K + g i)
    (h : ∀ i, (∑ l ∈ trail π i k, f l) + 2*K ≤ (trail π i k).card*K + 2*Y i)
    (hy : ∀ i, K ≤ Y i)
    (hf : ENNReal.ofReal (1+a) * ((longRows π k).card*K) ≤ ∑ i ∈ longRows π k, f i) :
    ENNReal.ofReal (1+b) * (Fintype.card ι * K) ≤ ∑ i, fee π k i * Y i := by
  rw [ENNReal.ofReal_add zero_le_one ha,ENNReal.ofReal_one] at hf
  have hx := extract hK he hf
  have hl := long_mass π k hK he h hy
  refine le_trans ?_ (hl.trans (sum_le_sum fun i _ => le_trans (one_mul (Y i)).symm.le
      (mul_le_mul_left (fees π k i) (Y i))))
  rw [ENNReal.ofReal_add zero_le_one hb,ENNReal.ofReal_one,add_mul,one_mul]
  refine add_le_add le_rfl ?_
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right hx (k:ℝ≥0∞)) (ENNReal.ofReal (1/2)))
  rw [← mul_assoc]
  exact (mul_le_mul_left (scale_long ha hb hk hm) K).trans_eq (by ring)

end Bulk.Reef

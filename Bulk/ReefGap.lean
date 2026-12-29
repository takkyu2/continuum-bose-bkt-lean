module

public import Bulk.ReefBound
public import Bulk.ReefTrail

/-! # Separating the mass already present from the increment due to deletion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open Finset
open scoped ENNReal Nat
variable {ι : Type} [DecidableEq ι] {π τ : Perm ι} {i : ι} {n k j : ℕ}

variable {K Y a : ℝ≥0∞} {f g : ι → ℝ≥0∞} {S : Finset ι}

lemma extract (hK : K ≠ ∞) (he : ∀ i, f i = K + g i)
    (h : (1+a) * (S.card*K) ≤ ∑ i ∈ S, f i) :
    a * (S.card*K) ≤ ∑ i ∈ S, g i := by
  simp only [he,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  rw [add_mul,one_mul] at h
  exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hK)).mp h

lemma distribute (hK : K ≠ ∞) (he : ∀ i, f i = K + g i)
    (h : (∑ i ∈ S, f i) + 2*K ≤ S.card*K + 2*Y) :
    2*K + ∑ i ∈ S, g i ≤ 2*Y := by
  simp only [he,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  rw [add_assoc,add_comm _ (2*K)] at h
  exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hK)).mp h

lemma half_credit (h : 2*K + a ≤ 2*Y) :
    K + a*ENNReal.ofReal (1/2) ≤ Y := by
  have he : 2*ENNReal.ofReal (1/2) = 1 := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)];norm_num
  apply (ENNReal.mul_le_mul_iff_right (show (2:ℝ≥0∞) ≠ 0 by simp) ENNReal.ofNat_ne_top).mp
  rwa [mul_add,mul_left_comm (2:ℝ≥0∞) a,he,mul_one]

lemma fees (π : Perm ι) (k : ℕ) (i : ι) : 1 ≤ fee π k i := by
  unfold fee; split <;> norm_num

end Bulk.Reef

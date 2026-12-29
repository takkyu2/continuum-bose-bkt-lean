module

public import Bulk.SurgeSchedule

/-! # A positive error term on winding-conditioned traces -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surge

open Block Wire Route Classical
open scoped ENNReal

variable {S T U : Finset Point} {b k i j l m t : ℕ} {x : Point}
    {p q c d r : ℝ} {f g : (Point → Prop) → ℝ}

open scoped ENNReal
open MeasureTheory

def levy (b m t : ℕ) (p : ℝ) (U : Finset Point) :=
  ENNReal.ofReal (stake b m t * fee b t p U)

lemma stake_nn (b m t : ℕ) : 0 ≤ stake b m t := by unfold stake vol;positivity

lemma Sound.small (h : Sound b t p) (m : ℕ) :
    ∑ U ∈ (region b (height t)).powerset, levy b m t p U * ENNReal.ofReal (p^U.card) ≤
      ENNReal.ofReal (stake b m t * bill b t) := by
  have hn (U) := mul_nonneg (stake_nn b m t) (h.fee_nn U)
  simp_rw [levy,← ENNReal.ofReal_mul (hn _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (hn _) (pow_nonneg h.nn _))]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [mul_assoc (stake b m t),← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h.fee_bound (stake_nn _ _ _)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ}

lemma Sound.draw (h : Sound b t p) {a : (ι → Paint) → ℝ} (X : ι → Point) (w : ι → Paint → ℝ)
    (F : Point → Prop) (hw : RebateLaw w a) (hr : r ≤ 1) (ht : Tail m M r p)
    (hs : ∀ z ∈ region b (height t), ¬F z → Ready X w r M z) (u : ℝ≥0∞) :
    ∑ c, u * ENNReal.ofReal (a c) * ENNReal.ofReal (stake b m t * ruin b t (short m X c)) ≤
      ∑ U ∈ (region b (height t)).powerset, levy b m t p U * (if ∀ z ∈ U, F z then u else 0) := by
  have hw' := hw.unit
  have h1 := h.total hw' (short m X) F (fun _ hT => short_flags hw hr h.nn ht hs hT)
  have hn := stake_nn b m t
  have h2 := mul_le_mul_of_nonneg_left h1 hn
  have h3 := mul_le_mul_right (ENNReal.ofReal_le_ofReal h2) u
  refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
  · rw [← avg_left,avg,ENNReal.ofReal_sum_of_nonneg (fun c _ => mul_nonneg (hw'.nn c)
      (mul_nonneg hn (show 0 ≤ ruin b t (short m X c) from mark_nn _))),Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [ENNReal.ofReal_mul (hw'.nn c),mul_assoc]
  · rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg
      (fun U _ => mul_nonneg hn (mul_nonneg (h.fee_nn U) (show 0 ≤ test F U from mark_nn _))),Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    unfold levy test
    by_cases he : ∀ z ∈ U,F z
    · rw [ite_eq_left he,mark_true he,mul_one,mul_comm]
    · rw [ite_eq_right he,mark_false he];simp

end Bulk.Surge

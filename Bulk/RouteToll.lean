module

public import Bulk.RouteTrials

/-! # A finite family of costs which can be integrated against the original flags -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


open scoped ENNReal

variable {r p : ℝ} {M : ℕ}

def toll (b m j : ℕ) (p : ℝ) (U : Finset Point) := ENNReal.ofReal (4*m*price b j p U)

lemma toll_finite (b m j : ℕ) (p : ℝ) (U : Finset Point) : toll b m j p U ≠ ⊤ :=
  ENNReal.ofReal_ne_top

lemma toll_small (hb : 1 ≤ b) (hp : 0 ≤ p) (h : (b:ℝ)^6 * (2*p) ≤ 1/8) (j m : ℕ) :
    ∑ U ∈ (region b j).powerset, toll b m j p U * ENNReal.ofReal (p^U.card) ≤
      ENNReal.ofReal (m * vol b j) := by
  have ht (U : Finset Point) : 0 ≤ 4 * (m:ℝ) * price b j p U :=
    mul_nonneg (by positivity) (price_nn hp _ _ _)
  simp_rw [toll,← ENNReal.ofReal_mul (ht _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (ht _) (pow_nonneg hp _))]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [mul_assoc (4*(m:ℝ)),← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (price_small hb hp h j) (Nat.cast_nonneg m : (0:ℝ) ≤ _)]

lemma draw_toll {a : (ι → Paint) → ℝ} (X : ι → Point) (w : ι → Paint → ℝ) (F : Point → Prop)
    (hw : RebateLaw w a) (hr : r ≤ 1) (hp : 0 ≤ p) (ht : Tail m M r p)
    (h : ∀ z ∈ region b j, ¬ F z → Ready X w r M z) (u : ℝ≥0∞) :
    ∑ c, u * ENNReal.ofReal (a c) * ENNReal.ofReal (4*m * deficit b m j X c) ≤
      ∑ U ∈ (region b j).powerset, toll b m j p U * (if ∀ z ∈ U, F z then u else 0) := by
  have hw' := hw.unit
  have h1 := avg_deficit hw' (F := F) (fun _ hT => short_flags hw hr hp ht h hT)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4*(m:ℝ))
  have h3 : u * ENNReal.ofReal (4*m * avg a (deficit b m j X)) ≤
      u * ENNReal.ofReal (4*m * ∑ U ∈ (region b j).powerset, price b j p U * mark (∀ z ∈ U,F z)) :=
    mul_le_mul_right (ENNReal.ofReal_le_ofReal h2) _
  refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
  · rw [← avg_left,avg,ENNReal.ofReal_sum_of_nonneg (fun c _ => mul_nonneg (hw'.nn c)
      (mul_nonneg (by positivity) (deficit_nn _ _ _ _ _))),Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [ENNReal.ofReal_mul (hw'.nn c),mul_assoc]
  · rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg
      (fun U _ => mul_nonneg (by positivity) (mul_nonneg (price_nn hp _ _ _) (mark_nn _))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    unfold toll
    by_cases he : ∀ z ∈ U,F z
    · rw [ite_eq_left he,mark_true he,mul_one,mul_comm]
    · rw [ite_eq_right he,mark_false he];simp

end Bulk.Route

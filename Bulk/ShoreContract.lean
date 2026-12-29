module

public import Bulk.ShorePeel

/-! # Exponential concentration without a union bound over lengths -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shore
open MeasureTheory Finset
open scoped ENNReal Nat
variable {Y : ℕ → ℝ → ℝ≥0∞} {Z : ℕ → ℝ≥0∞} {P : ℕ → ℝ}
  {a b t q L r x D ε C T : ℝ} {B n k i m j : ℕ} {v : Space → ℝ≥0∞}

lemma propagate (hP : 0 ≤ P i)
    (h : Y k (a-((i+1:ℕ):ℝ)) ≤
      ENNReal.ofReal (Real.exp (t*(b-(a-((i+1:ℕ):ℝ))))) * Z k)
    (hz : Z k ≤ ENNReal.ofReal (Real.exp (q*((i+1:ℕ):ℝ))) * Z n) :
    ENNReal.ofReal (P i) * Y k (a-((i+1:ℕ):ℝ)) ≤
    ENNReal.ofReal (P i * Real.exp ((q+t)*((i+1:ℕ):ℝ))) *
      (ENNReal.ofReal (Real.exp (t*(b-a))) * Z n) := by
  refine le_trans (mul_le_mul_right (h.trans (mul_le_mul_right hz _)) _) ?_
  rw [ENNReal.ofReal_mul hP,mul_assoc]
  apply mul_le_mul_right
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← Real.exp_add,← Real.exp_add]
  ring_nf <;> exact le_rfl

lemma contract (ht : 0 ≤ t) (hb : 0 ≤ b) (hP : ∀ i, 0 ≤ P i)
    (hs : ∑ i ∈ range B, P i * Real.exp ((q+t)*((i+1:ℕ):ℝ)) ≤ b)
    (hy : ∀ k ≤ n, ∀ a, Y k a ≤ Z k)
    (hm : ∀ k ≤ n, ∀ a, ENNReal.ofReal a * Y k a ≤
      ∑ i ∈ range (min k B), ENNReal.ofReal (P i) * Y (k-(i+1)) (a-((i+1:ℕ):ℝ)))
    (hz : ∀ k ≤ n, ∀ j ≤ k, Z (k-j) ≤ ENNReal.ofReal (Real.exp (q*j)) * Z k)
    (a : ℝ) : Y n a ≤ ENNReal.ofReal (Real.exp (t*(b-a))) * Z n := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    rcases le_or_gt a b with ha | ha
    · refine (hy n le_rfl a).trans ?_
      nth_rw 1 [← one_mul (Z n)]
      exact mul_le_mul_left (ENNReal.one_le_ofReal.mpr
        (Real.one_le_exp_iff.mpr (mul_nonneg ht (sub_nonneg.mpr ha)))) _
    have hpa := hb.trans_lt ha
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hpa).ne' ENNReal.ofReal_ne_top).mp
    refine (hm n le_rfl a).trans ?_
    let p := fun i : ℕ => P i * Real.exp ((q+t)*((i+1:ℕ):ℝ))
    have hp : ∀ i, 0 ≤ p i := fun i => mul_nonneg (hP i) (Real.exp_pos _).le
    have hs' : ∑ i ∈ range (min n B), p i ≤ a :=
      (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right n B))
        (fun i _ _ => hp i)).trans (hs.trans ha.le)
    refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal hs') _)
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hi' := (lt_min_iff.mp (mem_range.mp hi)).1
    have hn : n-(i+1) < n := by omega
    exact propagate (hP i) (ih _ hn (fun k hk => hy k (hk.trans hn.le))
      (fun k hk => hm k (hk.trans hn.le)) (fun k hk => hz k (hk.trans hn.le)) _)
      (hz n le_rfl _ hi')

end Bulk.Shore

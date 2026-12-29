module

public import Bulk.PackingBridge

/-! # Mesh-independent duration of the two boundary layers -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

variable {τ : ℝ}

def duration (h τ t : ℝ) : ℝ := if t ≤ τ then h else 0

lemma duration_nn (hh : 0 < h) (τ t : ℝ) : 0 ≤ duration h τ t := by
  unfold duration;split <;> positivity

lemma duration_start (hh : 0 < h) (hp : 0 < τ) (j : ℕ) :
    ∑ l : Fin j, duration h τ (fromStart h l) ≤ min (j*h) τ := by
  induction j with
  | zero => simp [hp.le]
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [fromStart,Fin.val_castSucc,Fin.val_last,Nat.cast_add_one] at ih ⊢
    by_cases hs : (j+1:ℝ)*h ≤ τ
    · rw [min_eq_left hs, show duration h τ ((j+1:ℝ)*h) = h by rw [duration,if_pos hs]]
      linarith [ih.trans (min_le_left _ _)]
    · rw [min_eq_right (le_of_not_ge hs),show duration h τ ((j+1:ℝ)*h) = 0 by rw [duration,if_neg hs],add_zero]
      exact ih.trans (min_le_right _ _)

lemma sum_both (h : ℝ) (p : ℝ → ℝ) (hn : ∀ t, 0 ≤ p t)
    (j : ℕ) : ∑ l : Fin j, p (span h l) ≤ 2 * ∑ l : Fin j, p (fromStart h l) := by
  have he := Equiv.sum_comp Fin.revPerm (fun l : Fin j => p (fromStart h l))
  have hu (l : Fin j) : fromStart h (Fin.revPerm l) = fromEnd h l := Gap.rev_time l h
  simp only [hu] at he
  rw [two_mul,← he]
  conv_rhs => lhs; rw [he]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  unfold span
  rcases le_total (fromStart h l) (fromEnd h l) with ht|ht
  · rw [min_eq_left ht];exact le_add_of_nonneg_right (hn _)
  · rw [min_eq_right ht];exact le_add_of_nonneg_left (hn _)

lemma duration_sum (hh : 0 < h) (hp : 0 < τ) (j : ℕ) :
    ∑ l : Fin j, duration h τ (span h l) ≤ 2*τ :=
  (sum_both h (duration h τ) (duration_nn hh τ) j).trans
    (mul_le_mul_of_nonneg_left ((duration_start hh hp j).trans (min_le_right _ _)) (by norm_num))

end Bulk.Packing

module

public import Bulk.PackingDuration
public import Bulk.PackingMiddle

/-! # Summing inverse-volume costs without losing a mesh factor -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

variable {τ : ℝ}

lemma decrement {a b : ℝ} (hb : 0 < b) (ha : b ≤ a) (he : h = a^2-b^2) :
    h * (1/a^3) ≤ 2/b-2/a := by
  have ha0 := hb.trans_le ha
  rw [he]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr ha)
    (show 0 ≤ 2*a^2-a*b-b^2 by nlinarith [sq_nonneg (a-b)])]

lemma sum_start (hh : 0 < h) (hp : 0 < τ) (j : ℕ) :
    ∑ l : Fin j, h * singular τ (fromStart h l) ≤ 2/√τ-2/√(j*h+τ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [fromStart,Fin.val_castSucc,Fin.val_last,Nat.cast_add_one] at ih ⊢
    have hz : h * singular τ ((j+1:ℝ)*h) ≤
        2/√(j*h+τ)-2/√((j+1:ℝ)*h+τ) := by
      apply decrement (by positivity)
      · gcongr;linarith
      · rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
    linarith

lemma sum_singular (hh : 0 < h) (hp : 0 < τ) (j : ℕ) :
    ∑ l : Fin j, h * singular τ (span h l) ≤ 4/√τ := by
  have he := sum_both h (fun t => h * singular τ t)
    (fun t => mul_nonneg hh.le (singular_nn _ _)) j
  refine he.trans ?_
  rw [show 4/√τ=2*(2/√τ) by ring]
  exact mul_le_mul_of_nonneg_left ((sum_start hh hp j).trans
    (sub_le_self _ (by positivity))) (by norm_num)

end Bulk.Packing

module

public import Bulk.LocalIncrement
public import Bulk.UnfoldLegs

/-! # Truncate the energy charged to each moved particle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal

open FieldBound
variable {v : Space → ℝ≥0∞} {A L : ℝ} {m n : ℕ}
  {f : (Fin n → Space) → ℝ}

def term (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (i j : Fin n) (X : Fin n → Space) : ℝ :=
  if i = j then 0 else (min (pairValue v L (X i - X j)) m).toReal

def row (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (i : Fin n) (X : Fin n → Space) : ℝ :=
  ∑ j, term v L m i j X

def clip (v : Space → ℝ≥0∞) (L A : ℝ) (m : ℕ) (i : Fin n) (X : Fin n → Space) : ℝ :=
  min A (row v L m i X)

lemma term_nonneg (i j : Fin n) (X : Fin n → Space) : 0 ≤ term v L m i j X := by
  unfold term
  split_ifs <;> positivity

lemma clip_range (ha : 0 ≤ A) (i : Fin n) (X : Fin n → Space) :
    0 ≤ clip v L A m i X ∧ clip v L A m i X ≤ A :=
  ⟨le_min ha (sum_nonneg fun j _ => term_nonneg i j X),min_le_left _ _⟩

lemma clip_abs (ha : 0 ≤ A) (i : Fin n) (X : Fin n → Space) :
    |clip v L A m i X| ≤ A := by
  rw [abs_of_nonneg (clip_range ha i X).1]
  exact (clip_range ha i X).2

lemma clip_sum (v : Space → ℝ≥0∞) (L A : ℝ) (m : ℕ) (X : Fin n → Space) :
    ∑ i, clip v L A m i X ≤ 2 * energy v L m X := by
  refine (sum_le_sum fun i _ => min_le_right A (row v L m i X)).trans_eq ?_
  rw [energy,← mul_assoc,mul_inv_cancel₀ two_ne_zero,one_mul]
  rfl

lemma clip_periodic (v : Space → ℝ≥0∞) (L A : ℝ) (m : ℕ) (i : Fin n) :
    IsPeriodic L (clip v L A m i) := by
  intro X u
  have h (j : Fin n) : X i + period L (u i) - (X j + period L (u j)) =
      X i - X j + period L (u i - u j) := by
    rw [Unfold.period_sub]
    abel
  simp only [clip,row,term,h,Unfold.pairValue_add_period]

@[fun_prop] lemma clip_meas (hv : Measurable v) (L A : ℝ) (m : ℕ) (i : Fin n) :
    Measurable (clip v L A m i) := by
  unfold clip row term
  fun_prop

lemma clip_error (ha : 0 ≤ A) (i : Fin n) (X Z : Fin n → Space) :
    clip v L A m i (X+Z) * f X ^ 2 ≤
      2 * (clip v L A m i (X+Z) * f (X+Z)^2) + 2 * A * (f (X+Z)-f X)^2 := by
  obtain ⟨h₀,h₁⟩ := clip_range (v:=v) (m:=m) (L:=L) ha i (X+Z)
  have hs : f X ^ 2 ≤ 2 * f (X+Z)^2 + 2 * (f (X+Z)-f X)^2 := by
    nlinarith [sq_nonneg (2*f (X+Z)-f X)]
  linarith only [mul_le_mul_of_nonneg_left hs h₀,
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (f (X+Z)-f X))]

end Bulk.Local

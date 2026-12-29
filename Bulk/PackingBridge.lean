module

public import Bulk.GapTime
public import Bulk.ArmExpansionLaw

/-! # The one-point criterion at both ends of an arm -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

abbrev Trace (j : ℕ) := Fin (j+1) → Space

def fromStart (h : ℝ) (l : Fin j) : ℝ := ((l:ℕ)+1)*h

def fromEnd (h : ℝ) (l : Fin j) : ℝ := ((j:ℝ)-(l:ℕ))*h

def span (h : ℝ) (l : Fin j) := min (fromStart h l) (fromEnd h l)

def tip (h : ℝ) (l : Fin j) (a z : Space) :=
  if fromStart h l ≤ fromEnd h l then a else z

lemma from_pos (hh : 0 < h) (l : Fin j) :
    0 < fromStart h l ∧ 0 < fromEnd h l := by
  have : (l:ℝ) < j := by exact_mod_cast l.isLt
  unfold fromStart fromEnd;constructor <;> positivity

lemma span_pos (hh : 0 < h) (l : Fin j) : 0 < span h l :=
  lt_min (from_pos hh l).1 (from_pos hh l).2

lemma total_time (h : ℝ) (l : Fin j) :
    fromStart h l + fromEnd h l = (j+1:ℝ)*h := by unfold fromStart fromEnd;ring

def boost (B : ℝ) := 16 * Real.exp (9*B)

lemma boost_pos (B : ℝ) : 0 < boost B := by unfold boost; positivity

structure Bridge (h B : ℝ) (a z : Space) (μ : Measure (Trace j)) : Prop where
  start : ∀ᵐ w ∂μ, w 0 = a
  point : ∀ (l : Fin j) {φ : Space → ℝ≥0∞}, Measurable φ →
    (∫⁻ w, φ (w l.succ) ∂μ) ≤ ENNReal.ofReal (boost B) *
      ∫⁻ y, ENNReal.ofReal (heat (span h l) (y-tip h l a z))*φ y

lemma bridge_heat (hh : 0 < h) (hs : 0 < s) (hB : 1 ≤ B)
    (hd : s^2/B ≤ (j+1:ℝ)*h) (ha : ‖z-a‖ ≤ 6*s) (l : Fin j) (y : Space) :
    heat (fromStart h l) (y-a) * heat (fromEnd h l) (z-y) ≤
      (8*Real.exp (9*B)*heat ((j+1:ℝ)*h) (z-a))*heat (span h l) (y-tip h l a z) := by
  have he := total_time h l
  obtain ⟨h1,h2⟩ := from_pos hh l
  by_cases hl : fromStart h l ≤ fromEnd h l
  · rw [span,min_eq_left hl,tip,if_pos hl,mul_comm]
    exact mul_le_mul_of_nonneg_right (Gap.long (by linarith) hs hB hd ha _)
      (Unfold.heat_nonneg (from_pos hh l).1 _)
  · rw [span,min_eq_right (le_of_not_ge hl),tip,if_neg hl,← neg_sub z y,Unfold.heat_neg]
    exact mul_le_mul_of_nonneg_right (Gap.long (by linarith) hs hB hd ha _)
      (Unfold.heat_nonneg (from_pos hh l).2 _)

end Bulk.Packing

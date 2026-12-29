module

public import Bulk.PackingDuration
public import Bulk.PackingRare

/-! # The fraction of boundary time with a large displacement -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

variable {τ : ℝ} {μ : Measure (Trace j)} [IsProbabilityMeasure μ]

def sample (h τ ζ : ℝ) (a z : Space) (l : Fin j) (w : Trace j) :=
  duration h τ (span h l) * bad h ζ a z l w

def occupation (h τ ζ : ℝ) (a z : Space) (w : Trace j) :=
  (∑ l : Fin j, sample h τ ζ a z l w) / τ

lemma sample_int (h τ ζ : ℝ) (a z : Space) (l : Fin j) (μ : Measure (Trace j))
    [IsProbabilityMeasure μ] : Integrable (sample h τ ζ a z l) μ :=
  (far_int ζ (tip h l a z) l μ).const_mul _

lemma occupation_int (h τ ζ : ℝ) (a z : Space) (μ : Measure (Trace j))
    [IsProbabilityMeasure μ] : Integrable (occupation h τ ζ a z) μ :=
  (integrable_finsetSum _ (fun l _ => sample_int h τ ζ a z l μ)).div_const τ

lemma occupation_nn (hh : 0 < h) (hp : 0 < τ) (ζ : ℝ) (a z : Space) (w : Trace j) :
    0 ≤ occupation h τ ζ a z w :=
  div_nonneg (Finset.sum_nonneg fun l _ =>
    mul_nonneg (duration_nn hh _ _) (far_bounds ζ (tip h l a z) (w l.succ)).1) hp.le

lemma occupation_le (hh : 0 < h) (hp : 0 < τ) (ζ : ℝ) (a z : Space) (w : Trace j) :
    occupation h τ ζ a z w ≤ 2 := by
  unfold occupation
  rw [div_le_iff₀ hp]
  exact le_trans (Finset.sum_le_sum fun l _ =>
    mul_le_of_le_one_right (duration_nn hh τ _) (far_bounds ζ (tip h l a z) (w l.succ)).2)
    (duration_sum hh hp j)

lemma Bridge.occupation_mean (hb : Bridge h B a z μ) (hh : 0 < h) (hz : 0 < ζ)
    (hp : 0 < τ) : ∫ w, occupation h τ ζ a z w ∂μ ≤ 2 * toll B τ ζ := by
  unfold occupation
  rw [integral_div,integral_finsetSum _ (fun l _ => sample_int h τ ζ a z l μ),div_le_iff₀ hp]
  have he (l : Fin j) : ∫ w, sample h τ ζ a z l w ∂μ ≤ duration h τ (span h l) * toll B τ ζ := by
    unfold sample
    rw [integral_const_mul]
    by_cases hl : span h l ≤ τ
    · exact mul_le_mul_of_nonneg_left (hb.bad_mean hh hz l hl) (duration_nn hh τ _)
    · simp [duration,hl]
  refine (Finset.sum_le_sum (fun l _ => he l)).trans ?_
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (duration_sum hh hp j) (toll_pos B hp hz).le).trans_eq (by ring)

end Bulk.Packing

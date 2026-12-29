module

public import Bulk.PackingTail

/-! # Charging rare excursions near a time boundary -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

variable {τ : ℝ} {μ : Measure (Trace j)} [IsProbabilityMeasure μ]

def toll (B τ ζ : ℝ) := boost B * (factor * τ/ζ^2)

lemma toll_pos (B : ℝ) (ht : 0 < τ) (hz : 0 < ζ) : 0 < toll B τ ζ :=
  mul_pos (boost_pos _) (by have := factor_pos;positivity)

def bad (h ζ : ℝ) (a z : Space) (l : Fin j) (w : Trace j) :=
  far ζ (tip h l a z) (w l.succ)

lemma Bridge.bad_mean (hb : Bridge h B a z μ) (hh : 0 < h) (hz : 0 < ζ)
    (l : Fin j) (hl : span h l ≤ τ) : ∫ w, bad h ζ a z l w ∂μ ≤ toll B τ ζ := by
  have ht := span_pos hh l
  have h0 := boost_pos B
  have h1 := factor_pos
  apply (ENNReal.ofReal_le_ofReal_iff (toll_pos B (ht.trans_le hl) hz).le).mp
  rw [toll, ENNReal.ofReal_mul h0.le]
  unfold bad
  rw [ofReal_integral_eq_lintegral_ofReal (far_int ζ (tip h l a z) l μ)
    (Filter.Eventually.of_forall fun w => (far_bounds _ _ _).1)]
  refine le_trans (hb.point l (φ := fun y => ENNReal.ofReal (far ζ (tip h l a z) y))
    (meas_far _ _).ennreal_ofReal) ?_
  exact mul_le_mul' le_rfl ((tail_integral ht hz _).trans (ENNReal.ofReal_le_ofReal (by gcongr)))

end Bulk.Packing

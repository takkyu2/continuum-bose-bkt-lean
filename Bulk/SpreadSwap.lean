module

public import Bulk.SpreadRow

/-! # Interchanging the average and the form integral -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spread

open MeasureTheory Finset Classical Metric
open scoped ENNReal
open FieldBound Local

variable {n m : ℕ} {A L r d M : ℝ} {v : Space → ℝ≥0∞}

variable {C : Rows n} {f : (Fin n → Space) → ℝ}

lemma product (hu : Safe C L A) (hL : 0 < L) (hf : IsNice L f) (r : ℝ) (i : Fin n) :
    Integrable (Function.uncurry fun X z => C i (X + Pi.single i z) * f X ^ 2)
      ((volume.restrict (cells _ L)).prod (volume.restrict (ball (0:Space) (2*r)))) := by
  have : IsFiniteMeasure (volume.restrict (cells (Fin n) L)) :=
    ⟨by rw [Measure.restrict_apply_univ];exact volume_cells_lt_top hL⟩
  have : IsFiniteMeasure (volume.restrict (ball (0:Space) (2*r))) := finite_ball _
  obtain ⟨B,hB⟩ := hf.sq.bound hL
  refine Integrable.of_bound
    (((hu.meas i).comp (measurable_fst.add ((single_meas i).comp measurable_snd))).mul
      (hf.sq.continuous.measurable.comp measurable_fst)).aestronglyMeasurable
    (A*B) (.of_forall fun p => ?_)
  dsimp only [Function.uncurry]
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (hu.bdd i _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hu.bdd i p.1))

lemma swap (hu : Safe C L A) (ha : 0 ≤ A) (hL : 0 < L) (hf : IsNice L f)
    (hr : 0 < r) (i : Fin n) :
    (∫ X in cells _ L, update C A r i X * f X ^ 2) ≤
      (∫ z in ball (0:Space) (2*r), ∫ X in cells _ L, C i (X + Pi.single i z) * f X ^ 2) /
        vol (2*r) := by
  have hnew := hu.next hr ha
  have hi := product hu hL hf r i
  rw [← integral_integral_swap hi, ← integral_div]
  refine integral_mono (hf.sq.integrableOn_mul hL (hnew.meas i) (hnew.bdd i))
    (hi.integral_prod_left.div_const _) fun X => ?_
  change min _ (shifted C r i X) * _ ≤ (∫ z in ball (0:Space) (2*r),
    C i (X + Pi.single i z) * f X ^ 2) / _
  rw [integral_mul_const, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)

end Bulk.Spread

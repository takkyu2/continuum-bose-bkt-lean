module

public import Bulk.EstuarySort

/-! # Taking linear inequalities under the normalized sum over permutations -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Estuary
open MeasureTheory Metric Filter Topology
open _root_.Finset hiding dens
open scoped ENNReal Nat
open BoseGas2D.Gas (links pairSum links_permCongr pairSum_comp lintegral_comp_relabel lintegral_sum_type)
open Brook
open Shore (dens dens_meas)
variable {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {F : S → ℝ≥0∞}
    {n j k m i p r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {K H U V : ℝ≥0∞}

variable {D X Y : (Fin n → S) → ℝ≥0∞}

lemma sum_mono (h : ∀ w, X w ≤ Y w) : sumMass ν M E n X ≤ sumMass ν M E n Y :=
  mul_le_mul_right (sum_le_sum fun π _ =>
    lintegral_mono fun w => mul_le_mul_right (h w) _) _

lemma sum_scale (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (hD : Measurable D) (U : ℝ≥0∞) :
    sumMass ν M E n (fun w => U * D w) = U * sumMass ν M E n D := by
  rw [sumMass,sumMass,mul_left_comm U]
  conv_rhs => arg 2; rw [Finset.mul_sum]
  refine congrArg _ (sum_congr rfl fun π _ => ?_)
  have hm : Measurable fun w => dens M E π w * D w := (dens_meas hM hE π).mul hD
  rw [← lintegral_const_mul _ hm]
  exact lintegral_congr fun w => mul_left_comm _ _ _

lemma sum_plus (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (hD : Measurable D) (Y : (Fin n → S) → ℝ≥0∞) :
    sumMass ν M E n (fun w => D w + Y w) = sumMass ν M E n D + sumMass ν M E n Y := by
  rw [sumMass,sumMass,sumMass,← mul_add,← Finset.sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun π _ => ?_)
  have hm : Measurable fun w => dens M E π w * D w := (dens_meas hM hE π).mul hD
  simp_rw [mul_add]
  exact lintegral_add_left hm _

lemma sum_linear (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (hD : Measurable D) (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ w, U*D w ≤ K*X w + V*Y w) :
    U * sumMass ν M E n D ≤ K * sumMass ν M E n X + V * sumMass ν M E n Y := by
  rw [← sum_scale hM hE hD,← sum_scale hM hE hX,← sum_scale hM hE hY,← sum_plus hM hE (hX.const_mul K)]
  exact sum_mono h

end Bulk.Estuary

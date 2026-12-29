module

public import Gas.TagSorted
import all Gas.CycleSplit
public import BoseGas2D.Gas.LoopGasSplit

/-! # Insertion on one fixed complementary permutation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Empirical

open MeasureTheory Finset BoseGas2D.Gas
open BoseGas2D.Gas.Tag (sector sorted sector_map relabel card_block)
open scoped ENNReal Nat
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {M : S → S → ℝ≥0∞} {E : S → S → ℝ}

lemma joined (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (k : ℕ) {n : ℕ} (σ : Perm (Fin n)) :
    sector ν M E (sumCongr (finRotate k) σ) =
      ∫⁻ v : Fin n → S, links M σ v * ∫⁻ u : Fin k → S,
        links M (finRotate k) u * ENNReal.ofReal (Real.exp (-pairSum E (Sum.elim u v)))
          ∂(Measure.pi fun _ => ν) ∂(Measure.pi fun _ => ν) := by
  have hel (v : Fin n → S) : Measurable fun u : Fin k → S => Sum.elim u v := by
    refine measurable_pi_iff.2 fun i => ?_
    cases i with
    | inl i => exact measurable_pi_apply i
    | inr i => exact measurable_const
  have hh : Measurable fun w : Fin k ⊕ Fin n → S =>
      links M (sumCongr (finRotate k) σ) w * ENNReal.ofReal (Real.exp (-pairSum E w)) :=
    (measurable_links hM _).mul ((measurable_pairSum hE).neg.exp.ennreal_ofReal)
  rw [sector,lintegral_sum_type hh]
  refine lintegral_congr fun v => ?_
  erw [← lintegral_const_mul _ ((measurable_links hM _).mul
    (((measurable_pairSum hE).comp (hel v)).neg.exp.ennreal_ofReal))]
  refine lintegral_congr fun u => ?_
  rw [links_sumCongr]
  simp only [Pi.mul_apply,Pi.neg_apply,Function.comp_apply]
  ring

open BoseGas2D.Gas.Disk

lemma upper (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (h0 : ∀ w w', 0 ≤ E w w') (hs : ∀ w w', E w w' = E w' w) (k : ℕ) {n : ℕ}
    (σ : Perm (Fin n)) :
    sector ν M E (sumCongr (finRotate k) σ) ≤
      (∫⁻ u, links M (finRotate k) u ∂Measure.pi fun _ => ν) * sector ν M E σ := by
  have hm : Measurable fun v => links M σ v * ENNReal.ofReal (Real.exp (-pairSum E v)) :=
    (measurable_links hM σ).mul ((measurable_pairSum hE).neg.exp).ennreal_ofReal
  rw [joined hM hE, sector,← lintegral_const_mul _ hm]
  refine lintegral_mono fun v => ?_
  rw [mul_left_comm _ (links M σ v),← lintegral_mul_const _ (measurable_links hM _)]
  refine mul_le_mul_right (lintegral_mono fun u => mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ?_))) _) _
  rw [pairSum_sum_elim hs]
  exact (le_add_of_nonneg_right (pairSum_nonneg h0 _)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h0 _ _))

end Bulk.Empirical

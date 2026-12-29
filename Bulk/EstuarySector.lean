module

public import Bulk.EstuarySort

/-! # The contribution of one rooted cycle with the correct factorial -/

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

def contribution (ν : Measure S) (M : S → S → ℝ≥0∞) (E : S → S → ℝ)
    (F : S → ℝ≥0∞) (k : ℕ) [NeZero k] (Y : Fin n → S) :=
  ∫⁻ X, links M (finRotate k) X * extra E Y X * F (X 0) ∂Measure.pi fun _ => ν

lemma sector [NeZero k] (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (hs : ∀ x y, E x y = E y x) (hF : Measurable F) (σ : Perm (Fin n)) :
    focus ν M E F (Sum.inl 0) (sumCongr (finRotate k) σ) =
      ∫⁻ Y, dens M E σ Y * contribution ν M E F k Y ∂Measure.pi fun _ => ν := by
  let π := sumCongr (finRotate k) σ
  have hm : Measurable fun w => dens M E π w * F (w (Sum.inl 0)) :=
    (dens_meas hM hE π).mul (hF.comp (measurable_pi_apply _))
  rw [focus,lintegral_sum_type hm]
  refine lintegral_congr fun Y => ?_
  have hx : Measurable (extra E Y (k:=k)) :=
    ((BoseGas2D.Gas.measurable_pairSum hE).add (mixed_meas hE Y k)).neg.exp.ennreal_ofReal
  have hh : Measurable fun X => links M (finRotate k) X * extra E Y X * F (X 0) :=
    ((BoseGas2D.Gas.measurable_links hM _).mul hx).mul (hF.comp (measurable_pi_apply _))
  rw [contribution,← lintegral_const_mul _ hh]
  refine lintegral_congr fun X => ?_
  simp only [π,dens,extra,mixed,Sum.elim_inl,BoseGas2D.Gas.links_sumCongr,
    BoseGas2D.Gas.pairSum_sum_elim hs]
  rw [add_assoc,neg_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

lemma submass [NeZero k] (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (hs : ∀ x y, E x y = E y x) (hF : Measurable F) (n : ℕ) :
    sumMass ν M E n (contribution ν M E F k) ≤ sumMass ν M E (n+k) (count F) := by
  cases k with
  | zero => exact (NeZero.ne (0:ℕ) rfl).elim
  | succ k =>
    rw [← add_assoc,by_cycle hM hE hF]
    refine le_trans ?_ (single_le_sum (fun _ _ => zero_le)
      (mem_range.mpr (by omega : k < n+k+1)))
    rw [Nat.add_sub_cancel,sumMass]
    exact le_of_eq (congrArg _ (sum_congr rfl fun σ _ => (sector hM hE hs hF σ).symm))

end Bulk.Estuary

module

public import Bulk.GemMeasure
public import Bulk.OrderShort

/-! # Exact stick recursion for the bounded Lipschitz expectations -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}
open MeasureTheory
open scoped unitInterval


lemma Test.recursion (hF : Test F c) :
    pdOne F = ∫ a : I, pdOne (PD.shrink F a) := by
  have hp : MeasurePreserving cons ((volume : Measure I).prod joint) joint :=
    ⟨measurable_cons,cons_map⟩
  have he (a : I) (u : Stream) : observe F (cons (a,u)) = observe (PD.shrink F a) u := by
    simp only [observe,ranked_cons,PD.shrink]
  unfold pdOne
  conv_lhs => rw [← cons_map]
  rw [integral_map measurable_cons.aemeasurable hF.measurable.aestronglyMeasurable,
    integral_prod _ (show Integrable (fun x => observe F (cons x)) ((volume : Measure I).prod joint) from
      hp.integrable_comp_of_integrable hF.integrable)]
  simp only [he]

lemma Test.pd_lip (hF : Test F c) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |pdOne (PD.shrink F a) - pdOne (PD.shrink F b)| ≤ (2*c)*|a-b| := by
  unfold pdOne
  rw [← integral_sub (hF.shrink ha).integrable (hF.shrink hb).integrable,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=2*c*|a-b|) ?_).trans ?_
  · exact Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]
      exact hF.slope (sticks_profile u).sorted ha hb
  simp [Measure.real]

lemma Test.vs_pd (hF : Test F c) {u : ℕ → ℝ} (hu : Profile u) :
    |pdOne F - F u| ≤ 2*c := by
  have h : (∫ _ : Stream, F u ∂joint) = F u := by simp
  unfold pdOne
  rw [← h,← integral_sub hF.integrable (integrable_const _),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=2*c) ?_).trans ?_
  · exact Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs]
      exact hF.diameter (sticks_profile v).sorted hu
  simp [Measure.real]

lemma Test.vs_uniform (hF : Test F c) (n : ℕ) : |uniform n F - pdOne F| ≤ 2*c := by
  rw [abs_sub_comm]
  exact (difference (Ewens.flat_unit _) (g:=fun _ => 2*c)
    (fun τ : Perm (Fin n) => hF.vs_pd (cell_mass (orbit τ)).sorted)).trans_eq ((Ewens.flat_unit _).const _)

lemma interval (f : ℝ → ℝ) :
    (∫ u : I, f u) = ∫ t in (0:ℝ)..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  exact integral_subtype measurableSet_Icc _

end Bulk.PD

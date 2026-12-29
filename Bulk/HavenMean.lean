module

public import Bulk.HavenEdge

/-! # Exact pair-density integral when distant sets of paths do not interact -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Haven
open MeasureTheory Finset Activity Classical
open scoped ENNReal
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {M : Net ι Ω} {q D ε : ℝ} {i j : ι}
open BoseGas2D.Gas BoseGas2D.Gas.Expansion
variable (E : Energy Ω) (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (G : SimpleGraph ι)

def Energy.raw (w : ι → Ω) := ENNReal.ofReal (Real.exp (-pairSum E.f w))

lemma Energy.raw_meas : Measurable (E.raw (ι:=ι)) := by
  have hm : Measurable (fun w : ι → Ω => pairSum E.f w) := by
    unfold pairSum
    refine Measurable.const_mul (Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun j _ => ?_) _
    split
    · exact measurable_const
    exact E.meas.comp (f:=fun w : ι → Ω => (w i,w j)) (by fun_prop)
  exact hm.neg.exp.ennreal_ofReal

def Energy.Apart : Prop := ∀ᵐ w ∂Measure.pi μ, ∀ i j, i ≠ j → ¬G.Adj i j → E.f (w i) (w j) = 0

def Energy.mass := ∫⁻ w, E.raw w ∂Measure.pi μ

def Energy.mean := ∫ w, ∏ e ∈ G.edgeFinset, (1 - E.gap e w) ∂Measure.pi μ

lemma Energy.edge_form (ha : E.Apart μ G) :
    E.mass μ = ENNReal.ofReal (E.mean μ G) := by
  have hm (e : Sym2 ι) : Measurable (fun w => 1 - E.gap e w) := measurable_const.sub (E.gap_meas _)
  have h01 (e : Sym2 ι) (w) : 0 ≤ 1-E.gap e w ∧ 1-E.gap e w ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := E.gap_range e w
    constructor <;> linarith
  unfold Energy.mass Energy.mean
  rw [ofReal_integral_eq_lintegral_ofReal (Expansion.integrable_prod_edges _ hm h01 _)
    (.of_forall fun w => (Expansion.prod_edges_mem h01 _ w).1)]
  refine lintegral_congr_ae ?_
  filter_upwards [ha] with w hw
  simp only [Energy.raw,ArmExpansion.pairSum_eq_sum_edges E.f w G (E.pair w) (fun _ _ => rfl) hw,
    ← sum_neg_distrib,Real.exp_sum,Energy.gap,sub_sub_cancel]

def Energy.term (q : ℝ) (S : Finset ι) :=
  q ^ S.card * (1-q) ^ (Fintype.card ι-S.card) * expansionWeight μ G E.gap q S

def Energy.weight (q : ℝ) (S : Finset ι) := ENNReal.ofReal (E.term μ G q S)

lemma Energy.restrict {ν : ι → Measure Ω} [∀ i, IsProbabilityMeasure (ν i)]
    {G' : SimpleGraph ι} (q : ℝ) (S : Finset ι) (h : ∀ i ∈ S, μ i = ν i)
    (hg : ∀ i ∈ S, ∀ j ∈ S, (G.Adj i j ↔ G'.Adj i j)) :
    E.weight μ G q S = E.weight ν G' q S := by
  unfold weight term
  rw [ArmExpansion.expansionWeight_congr E.gap_meas E.depends q h hg]

end Bulk.Haven

module

public import Bulk.LayerVariance
public import Bulk.GridLowerAssembly
public import BoseGas2D.Planar.Currents

/-! # A three-dimensional stiffness bound from planar residuals -/

public section
open MeasureTheory Finset BoseGas2D
open scoped ENNReal
namespace Bulk.Layers
open Bulk.Cubic

variable {n : ℕ} [NeZero n]

theorem restrict_erased (l : Layer n) (S : Finset (Planar.Edge n)) :
    (fun m : Mask n => restrict m l) ⁻¹' {m | ∀ e ∈ S, m e = true} =
      {m | ∀ e ∈ S.image (edge l), m e = true} := by
  ext m
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Finset.forall_mem_image]; rfl

theorem restrict_sparse {p : ℝ} {μ : Measure (Mask n)}
    (h : ErasureBound p μ) (l : Layer n) :
    Planar.ErasureBound p (μ.map fun m => restrict m l) := by
  intro S
  rw [Measure.real, Measure.map_apply (Measurable.of_discrete) MeasurableSet.of_discrete,
    restrict_erased]
  simpa only [Measure.real, card_image_of_injective _ (edge_injective l)] using h (S.image (edge l))

theorem variance_bound {p c : ℝ} {M : ℕ}
    (hv : ∀ (ν : Measure (Planar.Mask n)) [IsProbabilityMeasure ν],
      Planar.ErasureBound p ν → c ≤ ∫ m, Planar.condVariance M m ∂ν)
    (μ : Measure (Mask n)) [IsProbabilityMeasure μ] (h : ErasureBound p μ) :
    n * c ≤ ∫ m, condVariance M m ∂μ := by
  have hplane (l : Layer n) : c ≤ ∫ m, Planar.condVariance M (restrict m l) ∂μ := by
    have hm : Measurable (fun m : Mask n => restrict m l) := Measurable.of_discrete
    haveI : IsProbabilityMeasure (μ.map fun m => restrict m l) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    have e := hv _ (restrict_sparse h l)
    rwa [integral_map hm.aemeasurable (Measurable.of_discrete).aestronglyMeasurable] at e
  calc
    _ = ∑ _z : ZMod n, c := by simp [ZMod.card]
    _ ≤ ∑ z : ZMod n, ∫ m, Planar.condVariance M (restrict m (false,z)) ∂μ :=
      sum_le_sum fun z _ => hplane (false,z)
    _ ≤ _ := by
      rw [← integral_finsetSum _ fun _ _ => Integrable.of_finite ..]
      exact integral_mono (Integrable.of_finite ..) (Integrable.of_finite ..) (variance_layers M)

open FlagMix

theorem stiffness_mix :
    ∃ (M : ℕ) (p c : ℝ) (n₀ : ℕ), 1 ≤ M ∧ 0 < p ∧ p < 1 ∧ 0 < c ∧
    ∀ (n : ℕ) [NeZero n], n₀ ≤ n → GridLower.MixBounds n M p (p^4) (n*c) 0 := by
  obtain ⟨M,p₀,c,n₀,hM,hp₀,hc,h⟩ := Planar.exists_current_bounds 1 one_pos
  let p := min (p₀ / 2) (1 / 2)
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨M,p,c,n₀,hM,hp,hp1,hc,fun n inst hn w hw hf => ?_⟩
  refine ⟨ofReal_mul_sum_le hw (by positivity) ?_,fun _ _ => by simp⟩
  have hr := fun V => toReal_rare (by positivity : 0 ≤ p ^ 4) hw V (hf V)
  have hh : ∀ F, 0 ≤ (w F).toReal := fun _ => ENNReal.toReal_nonneg
  exact le_sum_worstMean hp.le hp1.le (by linarith [show p ≤ p₀ / 2 from min_le_left _ _] : 2*p ≤ p₀)
    _ (variance_bound (fun μ _ he => (h n hn μ he).2)) hh hr

end Bulk.Layers

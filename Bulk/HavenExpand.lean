module

public import Bulk.HavenMean

/-! # A positive expansion and a joint exclusion bound under an edge-average test -/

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

theorem Energy.expand (ha : E.Apart μ G) (hs : Sparse (E.net μ G) q D) :
    E.mass μ = ∑ S, E.weight μ G q S ∧
    ∀ A : Finset ι, ∑ S : Finset ι with A ⊆ S, E.weight μ G q S ≤
      (ENNReal.ofReal (3*q))^A.card * E.mass μ := by
  obtain ⟨hp,he,ht⟩ := hs.shield.expansion hs.half
  have hq := hs.pos
  have hu : 0 ≤ 1-q := by linarith [hs.half]
  have hn (S : Finset ι) : 0 ≤ E.term μ G q S := by
    exact mul_nonneg (mul_nonneg (pow_nonneg hq.le _) (pow_nonneg hu _)) (hp S).le
  have h : E.mean μ G = ∑ S, E.term μ G q S := he
  rw [E.edge_form μ G ha]
  constructor
  · rw [h,ENNReal.ofReal_sum_of_nonneg (fun S _ => hn S)]
    rfl
  intro A
  have ht' : (∑ S : Finset ι with A ⊆ S, E.term μ G q S) ≤
      (3*q)^A.card * E.mean μ G := ht A
  have he' := ENNReal.ofReal_le_ofReal ht'
  rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => hn S),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity)] at he'
  exact he'

end Bulk.Haven

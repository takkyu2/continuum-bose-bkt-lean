module

public import Bulk.BatchTorus

/-! # Label splitting preserves volume and adds the phase -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

open PieceBounds
variable {m n k : ℕ} {L r : ℝ}

def joins (e : Fin m ⊕ Fin n ≃ Fin k) := Function.uncurry (glue e)

lemma joins_meas (e : Fin m ⊕ Fin n ≃ Fin k) : Measurable (joins e) :=
  measurable_glue e measurable_fst measurable_snd

lemma joins_preserves (e : Fin m ⊕ Fin n ≃ Fin k) : MeasurePreserving (joins e) := by
  refine ⟨joins_meas e,?_⟩
  ext A hA
  have hm : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hA
  have he := lintegral_glue e hm
  have hi : Measurable (A.indicator (fun _ => (1:ℝ≥0∞)) ∘ joins e) := hm.comp (joins_meas e)
  have hp := lintegral_prod_symm (μ := volume) (ν := volume) _ hi.aemeasurable
  rw [Measure.map_apply (joins_meas e) hA]
  have ht : (∫⁻ u, A.indicator (fun _ => (1:ℝ≥0∞)) (joins e u)) =
      ∫⁻ z, A.indicator (fun _ => (1:ℝ≥0∞)) z := hp.trans he.symm
  rw [lintegral_indicator hA,setLIntegral_const,one_mul] at ht
  rw [← ht]
  have ha := (joins_meas e) hA
  rw [← one_mul (volume _),← setLIntegral_const,← lintegral_indicator ha]
  exact lintegral_congr fun u => by simp [Set.indicator,mem_preimage]

lemma int_join {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Fin m ⊕ Fin n ≃ Fin k) {g : (Fin k → Space) → E} (hg : StronglyMeasurable g) :
    ∫ u, g (joins e u) = ∫ y, g y := by
  have hm := joins_preserves e
  exact (integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans
    (by rw [hm.map_eq])

def line (z : Space) (L : ℝ) (x : Fin k → Space) : ℝ :=
  ∑ i, (z 0*x i 0 + z 1*x i 1 + z 2*x i 2) / L

lemma line_meas (z : Space) (L : ℝ) : Measurable (line (k:=k) z L) := by
  unfold line;fun_prop

lemma line_join (e : Fin m ⊕ Fin n ≃ Fin k) (z : Space) (L : ℝ)
    (x : Fin m → Space) (y : Fin n → Space) :
    line z L (glue e x y) = line z L x + line z L y := by
  unfold line
  rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp only [glue_inl,glue_inr]

end Bulk.Batch

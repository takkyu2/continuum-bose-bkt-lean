module

public import Bulk.BatchCircle

/-! # Switching between positive prediction loss and a complex expectation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

variable {X : Type} [MeasureSpace X] {R : X → X → Prop} {d s : X → ℝ}
  {g : X → ℂ} {p : ℝ}

def plain (D : X → ℝ≥0∞) (x : X) := (D x).toReal

structure Density (D : X → ℝ≥0∞) : Prop where
  meas : Measurable D
  fin : (∫⁻ x, D x) ≠ ∞

variable {D : X → ℝ≥0∞}

lemma Density.weight (h : Density D) : Weight (plain D) :=
  ⟨h.meas.ennreal_toReal,fun _ => ENNReal.toReal_nonneg,
    integrable_toReal_of_lintegral_ne_top h.meas.aemeasurable h.fin⟩

lemma Density.mass (h : Density D) : (∫⁻ x, D x) = ENNReal.ofReal (∫ x, plain D x) := by
  unfold plain
  rw [integral_toReal h.meas.aemeasurable (ae_lt_top h.meas h.fin),ENNReal.ofReal_toReal h.fin]

lemma Density.loss_eq (h : Density D) (hs : Measurable s) {f : X → ℝ} (hf : Measurable f) :
    (∫⁻ x, D x * ENNReal.ofReal (loss (s x-f x))) =
      ENNReal.ofReal ((∫ x, plain D x) - (flow (plain D) s (fun x => wave (-f x))).re) := by
  have hg : Probe (fun _ _ => False) (fun x => wave (-f x)) :=
    ⟨wave_continuous.measurable.comp hf.neg,fun _ _ h => h.elim,fun _ => (norm_wave _).le⟩
  have hi := h.weight.flow_int hs hg
  let G := fun x => (plain D x:ℂ)*signal s (fun x => wave (-f x)) x
  have he : (flow (plain D) s (fun x => wave (-f x))).re = ∫ x, (G x).re :=
    (Complex.reCLM.integral_comp_comm hi).symm
  have hr : Integrable fun x => (G x).re := hi.re
  have hz (x) : plain D x - (G x).re = plain D x * loss (s x-f x) := by
    simp [G,loss,signal,sub_eq_add_neg,wave_add]
    ring
  have hint : Integrable (fun x => plain D x - (G x).re) := h.weight.int.sub hr
  have hn (x) : 0 ≤ plain D x - (G x).re := by
    rw [hz]
    exact mul_nonneg (h.weight.nn _) (loss_nonneg _)
  rw [he,← integral_sub h.weight.int hr,
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hn)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top h.meas h.fin] with x hx
  rw [hz,ENNReal.ofReal_mul (h.weight.nn _),plain,ENNReal.ofReal_toReal hx.ne]

lemma Density.loss_nn (h : Density D) (_hs : Measurable s) {f : X → ℝ} (hf : Measurable f) :
    0 ≤ (∫ x, plain D x) - (flow (plain D) s (fun x => wave (-f x))).re := by
  have hg : Probe (fun _ _ => False) (fun x => wave (-f x)) :=
    ⟨wave_continuous.measurable.comp hf.neg,fun _ _ h => h.elim,fun _ => (norm_wave _).le⟩
  exact sub_nonneg.mpr ((Complex.re_le_norm _).trans
    ((h.weight.weak _ s _ hg).trans_eq (one_mul _)))

end Bulk.Batch

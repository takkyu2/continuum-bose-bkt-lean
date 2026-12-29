module

public import Bulk.BatchLoss

/-! # Conversion for all invariant predictors -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

variable {X : Type} [MeasureSpace X] {R : X → X → Prop} {d s : X → ℝ}
  {g : X → ℂ} {p : ℝ}

variable {D : X → ℝ≥0∞} {c : ℝ}

def Paid (R : X → X → Prop) (D : X → ℝ≥0∞) (s : X → ℝ) (c : ℝ) :=
  ∀ f : X → ℝ, Measurable f → Still R f →
    ENNReal.ofReal c * (∫⁻ x, D x) ≤ ∫⁻ x, D x * ENNReal.ofReal (loss (s x-f x))

lemma Paid.damp (h : Paid R D s c) (hd : Density D) (hs : Measurable s) (hc : 0 ≤ c) :
    Damp R (plain D) s (1-c) := by
  apply damp_of_circle hd.weight hs
  intro f hf hr
  have he := h f hf hr
  rw [hd.mass,← ENNReal.ofReal_mul hc,hd.loss_eq hs hf,
    ENNReal.ofReal_le_ofReal_iff (hd.loss_nn hs hf)] at he
  linarith

lemma Damp.paid (h : Damp R (plain D) s p) (hd : Density D) (hs : Measurable s)
    (hc : 0 ≤ c) (hp : p ≤ 1-c) : Paid R D s c := by
  intro f hf hr
  have hg : Probe R (fun x => wave (-f x)) :=
    ⟨wave_continuous.measurable.comp hf.neg,
      fun x y h => by simp only [hr x y h],fun _ => (norm_wave _).le⟩
  rw [hd.mass,← ENNReal.ofReal_mul hc,hd.loss_eq hs hf]
  apply ENNReal.ofReal_le_ofReal
  have he := (Complex.re_le_norm _).trans (h _ hg)
  linarith [mul_le_mul_of_nonneg_right hp (integral_nonneg hd.weight.nn : 0 ≤ ∫ x, plain D x)]

end Bulk.Batch

module

public import Bulk.RotorUpgrade
public import Bulk.RotorSmooth

/-! # Positive kernel payments and normalized real integrals -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal

variable {X : Type} [MeasureSpace X] {R : X → X → Prop} {d s o : X → ℝ}
    {z : Space} {u n m : ℕ} {p q H A : ℝ} {F : X → ℝ → ℝ} {f g : ℝ → ℝ}

variable {D : X → ℝ≥0∞} {W : ℝ≥0∞} {a : X → ℝ}

lemma loss_eq (h : Density D) (hf : Cost z u f) (ha : Measurable a) :
    (∫⁻ x, D x * ENNReal.ofReal (f (a x))) =
      ENNReal.ofReal (∫ x, plain D x * f (a x)) := by
  obtain ⟨H,_,hh⟩ := hf.cap
  have hI := integrable_product h.weight (s:=fun x => f (a x))
    (hf.meas.comp ha) (fun _ => hf.nn _) (fun _ => hh _)
  rw [ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall fun x => mul_nonneg (h.weight.nn _) (hf.nn _))]
  apply lintegral_congr_ae
  filter_upwards [ae_lt_top h.meas h.fin] with x hx
  rw [ENNReal.ofReal_mul (h.weight.nn x),plain,ENNReal.ofReal_toReal hx.ne]

def Tax (z : Space) (u : ℕ) (R : X → X → Prop) (D : X → ℝ≥0∞) (s : X → ℝ) (W : ℝ≥0∞) :=
  ∀ f, Short z u f → ∀ g, Measurable g → Still R g →
    W ≤ ∫⁻ x, D x * ENNReal.ofReal (f (s x-g x))

lemma Tax.enlarge (h : Tax z u R D s W) (hz : Function.Injective (code z)) (hu : 1 ≤ u)
    (hd : Density D) (hs : Measurable s) (ho : Measurable o) (hi : Still R o)
    (he : ∀ x, ∃ w, s x = o x + code z w)
    (hF : Family z u R (plain D) F) :
    W.toReal ≤ ∫ x, plain D x * F x (s x) := by
  refine Roll.enlarge hz hu hd.weight hs ho hi he ?_ hF
  intro f hf g hg hgi
  have hv := h _ hf _ hg hgi
  rw [loss_eq (a:=fun x => s x - g x) hd hf.toCost (hs.sub hg)] at hv
  exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun x =>
    mul_nonneg (hd.weight.nn x) (hf.nn _)) hv

lemma Pass.pay (h : Pass z u R (plain D) s p) (hd : Density D) (hs : Measurable s)
    (hp : 0 ≤ p) (hf : Cost z u f) {g : X → ℝ} (hg : Measurable g) (hi : Still R g) :
    ENNReal.ofReal p * (∫⁻ x, D x) ≤ ∫⁻ x, D x * ENNReal.ofReal (f (s x-g x)) := by
  rw [hd.mass,← ENNReal.ofReal_mul hp,loss_eq (a:=fun x => s x - g x) hd hf (hs.sub hg)]
  exact ENNReal.ofReal_le_ofReal (h _ (hf.shift hg hi _))

end Bulk.Roll

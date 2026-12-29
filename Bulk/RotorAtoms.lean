module

public import Bulk.RotorIntegral
public import Bulk.RotorDensity

/-! # Tests of the sum of two independent increments -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal

variable {z : Space} {u v : ℕ} {f : ℝ → ℝ} {G : Type} {ω : G → ℝ}
    {a b : G → ℝ≥0∞} {U V : ℝ≥0∞}

def Credits (z : Space) (u : ℕ) (ω : G → ℝ) (a : G → ℝ≥0∞) (U : ℝ≥0∞) : Prop :=
  ∀ f, Cost z u f → U ≤ ∑' g, a g * ENNReal.ofReal (f (ω g))

lemma credits_zero (z : Space) (ω : G → ℝ) (a : G → ℝ≥0∞) :
    Credits z 0 ω a (∑' g, a g) := by
  intro f hf
  refine tsum_le_tsum fun g => ?_
  have hh : 1 ≤ f (ω g) := hf.floor _
  simpa using mul_le_mul_right (ENNReal.ofReal_le_ofReal hh) (a g)

lemma Credits.le (ha : Credits z u ω a U) : U ≤ ∑' g, a g := by
  simpa using ha (fun _ => 1) ⟨measurable_const,fun _ => zero_le_one,
    ⟨1,zero_le_one,fun _ => le_rfl⟩,fan_floor (fun _ => le_rfl) _ _⟩

lemma Cost.slide (hf : Cost z u f) (x : ℝ) : Cost z u (fun y => f (y+x)) := by
  obtain ⟨H,hH,h⟩ := hf.cap
  refine ⟨hf.meas.comp (measurable_id.add_const _),fun _ => hf.nn _,
    ⟨H,hH,fun _ => h _⟩,fun t => ?_⟩
  rw [fan_translate]
  exact hf.floor _

lemma Cost.after (hf : Cost z (u+v) f) : Cost z u (fan z v f) := by
  obtain ⟨H,hH,h⟩ := hf.cap
  have hb : Bounded H (X:=ℝ) (fun _ => f) :=
    ⟨hf.meas.comp measurable_snd,fun _ => hf.nn,fun _ => h⟩
  have hc := hb.fan z v
  refine ⟨hc.along measurable_id,hc.nn 0,⟨H,hH,hc.le 0⟩,fun t => ?_⟩
  rw [← fan_add]
  exact hf.floor _

variable [Countable G]

lemma Credits.average (ha : Credits z u ω a U) (hf : Cost z (u+v) f)
    (hfin : (∑' g, a g) ≠ ∞) (hU : U ≠ 0) :
    ∃ g, Cost z v g ∧ ∀ t, U * ENNReal.ofReal (g t) =
      ∑' h, a h * ENNReal.ofReal (f (ω h + t)) := by
  let mG : MeasurableSpace G := ⊤
  let sG : MeasureSpace G := ⟨Measure.count⟩
  let cG : MeasurableSingletonClass G := ⟨fun _ => trivial⟩
  let fG : SFinite (volume : Measure G) := inferInstanceAs (SFinite (Measure.count : Measure G))
  have hd : Density a := ⟨measurable_of_countable _,by
    change (∫⁻ g, a g ∂Measure.count) ≠ ∞
    rwa [lintegral_count]⟩
  have hu := ne_top_of_le_ne_top hfin ha.le
  have hp := ENNReal.toReal_pos hU hu
  let F (g : G) (t : ℝ) := f (t + ω g)
  obtain ⟨H,hH,h⟩ := hf.cap
  have hw := hd.weight
  have hm : Measurable ω := measurable_of_countable _
  have hb : Bounded H F :=
    ⟨hf.meas.comp (measurable_snd.add (hm.comp measurable_fst)),
      fun _ _ => hf.nn _,fun _ _ => h _⟩
  have hcurve : Measurable (curve (plain a) F) := by
    have hme : Measurable (fun t : ℝ × G => plain a t.2 * F t.2 t.1) :=
      (hw.meas.comp measurable_snd).mul (hb.meas.comp measurable_swap)
    exact hme.stronglyMeasurable.integral_prod_right.measurable
  have he (t : ℝ) (k : ℝ → ℝ) {j : ℕ} (hk : Cost z j k) :
      (∑' g, a g * ENNReal.ofReal (k (ω g+t))) =
        ENNReal.ofReal (∫ g, plain a g * k (t+ω g)) := by
    rw [← lintegral_count]
    simp_rw [add_comm t]
    exact loss_eq (a:=ω) (f:=fun y => k (y+t)) hd (hk.slide t) hm
  refine ⟨fun t => curve (plain a) F t / U.toReal,
    ⟨hcurve.div_const _,fun t => div_nonneg (curve_nn hw hb t) hp.le,
      ⟨_,div_nonneg (mul_nonneg hH (integral_nonneg hw.nn)) hp.le,
        fun t => div_le_div_of_nonneg_right (curve_cap hw hb t) hp.le⟩,?_⟩,?_⟩
  · intro t
    rw [fan_div,curve_fan hw hb,le_div_iff₀ hp,one_mul]
    have hh := ha _ (hf.after.slide t)
    rw [he t _ hf.after] at hh
    have hh' := ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun g =>
      mul_nonneg (hw.nn g) (hf.after.nn _)) hh
    simpa only [curve,F,fan_translate] using hh'
  · intro t
    rw [ENNReal.ofReal_div_of_pos hp,ENNReal.ofReal_toReal hu,ENNReal.mul_div_cancel hU hu,
      he t _ hf]
    rfl

lemma Credits.product [Mul G] (ha : Credits z u ω a U) (hb : Credits z v ω b V)
    (hfin : (∑' g, a g) ≠ ∞) (hω : ∀ h k, ω (h*k) = ω h + ω k)
    (hf : Cost z (u+v) f) :
    U * V ≤ ∑' k, b k * ∑' h, a h * ENNReal.ofReal (f (ω (h*k))) := by
  by_cases hU : U = 0
  · simp [hU]
  obtain ⟨g,hg,he⟩ := ha.average hf hfin hU
  refine (mul_le_mul_right (hb _ hg) U).trans_eq ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [mul_left_comm,he]
  simp_rw [hω]

end Bulk.Roll

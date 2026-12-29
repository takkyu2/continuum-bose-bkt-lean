module

public import Bulk.Quota

/-! # Subtracting the guaranteed weight before integrating the next increment -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal

variable {z : Space} {u v j t s : ℕ} {f : ℝ → ℝ} {G : Type} {ω : G → ℝ}
    {a b : G → ℝ≥0∞} {U V : ℝ≥0∞}

lemma Quota.test (hf : Quota z u s f) (hs : 1 ≤ s) : Cost z u f := by
  refine ⟨hf.meas,hf.nn,hf.cap,?_⟩
  simpa using hf.line 1 hs

variable [Countable G]

lemma Pays.average (ha : Pays z u s ω a U) (hs : 1 ≤ s)
    (hf : Quota z u (s+t) f) (hfin : (∑' g, a g) ≠ ∞) (hpos : (∑' g, a g) ≠ 0) :
    ∃ g, Quota z u t g ∧ ∀ r, U + (∑' i, a i) * ENNReal.ofReal (g r) =
      ∑' h, a h * ENNReal.ofReal (f (ω h + r)) := by
  let mG : MeasurableSpace G := ⊤
  let sG : MeasureSpace G := ⟨Measure.count⟩
  let cG : MeasurableSingletonClass G := ⟨fun _ => trivial⟩
  let fG : SFinite (volume : Measure G) := inferInstanceAs (SFinite (Measure.count : Measure G))
  have hd : Density a := ⟨measurable_of_countable _,by
    change (∫⁻ g, a g ∂Measure.count) ≠ ∞
    rwa [lintegral_count]⟩
  have hu := ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin) ha.le
  have hp := ENNReal.toReal_pos hpos hfin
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
  let P := (∑' g, a g).toReal
  have hmP : (∫ g, plain a g) = P := by
    have hh := hd.mass
    change (∫⁻ g, a g ∂Measure.count) = _ at hh
    rw [lintegral_count] at hh
    unfold P
    rw [hh,ENNReal.toReal_ofReal (integral_nonneg hw.nn)]
  have her (k : ℝ → ℝ) (hk : Cost z u k) :
      (∑' g, a g * ENNReal.ofReal (k (ω g))) = ENNReal.ofReal (∫ g, plain a g * k (ω g)) := by
    rw [← lintegral_count]
    exact loss_eq hd hk hm
  have hl (j : ℕ) (hj : j ≤ t) (r : ℝ) :
      U.toReal + (j:ℝ)*P ≤ fan z (j*u) (curve (plain a) F) r := by
    have hh := hf.drop hj r
    have hhh := ha _ hh
    rw [her _ (hh.test hs)] at hhh
    have hx := ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun g =>
      mul_nonneg (hw.nn g) (hh.nn _)) hhh
    have hI := (hb.fan z (j*u)).int hw (s:=fun _ => r) measurable_const
    simp only [F,fan_translate] at hI
    simp only [mul_sub] at hx
    simp_rw [add_comm (ω _) r] at hx
    rw [integral_sub hI (hw.int.mul_const _),integral_mul_const,hmP] at hx
    rw [curve_fan hw hb]
    simp only [F,curve,fan_translate]
    rwa [mul_comm (j:ℝ),← le_sub_iff_add_le]
  have hn (r : ℝ) : U.toReal ≤ curve (plain a) F r := by
    simpa only [Nat.cast_zero,zero_mul,add_zero,fan_zero] using hl 0 (Nat.zero_le _) r
  refine ⟨fun r => (curve (plain a) F r - U.toReal)/P,
    ⟨(hcurve.sub_const _).div_const _,fun r => div_nonneg (sub_nonneg.mpr (hn r)) hp.le,
      ⟨_,div_nonneg (mul_nonneg hH (integral_nonneg hw.nn)) hp.le,
        fun r => div_le_div_of_nonneg_right
          ((sub_le_self _ ENNReal.toReal_nonneg).trans (curve_cap hw hb r)) hp.le⟩,?_⟩,?_⟩
  · intro j hj r
    rw [fan_div,fan_sub,le_div_iff₀ hp,le_sub_iff_add_le,add_comm]
    exact hl j hj r
  intro r
  have htest := hf.test (show 1 ≤ s+t by omega)
  unfold P
  rw [her _ (htest.slide r),
    ENNReal.ofReal_div_of_pos hp,ENNReal.ofReal_toReal hfin,ENNReal.mul_div_cancel hpos hfin,
    add_comm U]
  conv_lhs => rhs;rw [← ENNReal.ofReal_toReal hu]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hn r)) ENNReal.toReal_nonneg,sub_add_cancel]
  simp only [F,curve,add_comm r]

end Bulk.Roll

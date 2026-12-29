-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified from CurrentsNoise.lean. Hoeffding bounds the large-angle event.
module

public import BoseGas2D.Planar.CurrentsNoise
import Mathlib.Probability.Moments.SubGaussian

/-! # A genuinely large report error is exponentially unlikely -/

public section
noncomputable section

open MeasureTheory Set ProbabilityTheory BoseGas2D.Planar.TurnExp
open scoped NNReal
namespace BoseGas2D.Planar.Currents

lemma phase_upper {f : UnitAddCircle → ℝ} (hf : Continuous f)
    (hb : ∀ u, |f u| ≤ 3) (hc : ∫ u, f u ∂phaseLaw 0 = 0) (M : ℕ) [NeZero M] :
    (phasesLaw M 0).real {y | (M:ℝ)/8 ≤ ∑ j, f (y j)} ≤ Real.exp (-((M:ℝ)/1152)) := by
  have hM : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have h : HasSubgaussianMGF f 9 (phaseLaw 0) := by
    have hd := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hf.aemeasurable
      (.of_forall fun u => show f u ∈ Icc (-3:ℝ) 3 from abs_le.mp (hb u)) hc
    convert hd using 1
    apply NNReal.eq
    norm_num
  have hind : iIndepFun (fun j y => f (y j)) (phasesLaw M 0) :=
    iIndepFun_pi (X := fun _ => f) (fun _ => hf.aemeasurable)
  have hh := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (c := fun _ => 9)
    (s := Finset.univ) (fun i _ => ?_) (by positivity : 0 ≤ (M:ℝ)/8)
  · refine hh.trans_eq ?_
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  · have he := measurePreserving_eval (fun _ : Fin M => phaseLaw 0) i
    exact HasSubgaussianMGF.of_map he.measurable.aemeasurable (X := f) (by
      change HasSubgaussianMGF f 9 ((Measure.pi fun _ : Fin M => phaseLaw 0).map (Function.eval i))
      rw [he.map_eq]; exact h)

lemma phase_tail {f : UnitAddCircle → ℝ} (hf : Continuous f)
    (hb : ∀ u, |f u| ≤ 3) (hc : ∫ u, f u ∂phaseLaw 0 = 0) (M : ℕ) [NeZero M] :
    (phasesLaw M 0).real {y | (M:ℝ)/8 ≤ |∑ j, f (y j)|} ≤ 2 * Real.exp (-((M:ℝ)/1152)) := by
  have h₁ := phase_upper hf hb hc M
  have h₂ := phase_upper hf.neg (fun u => by simpa using hb u)
    (by simp [integral_neg,hc]) M
  refine (measureReal_mono (s₂ := {y | (M:ℝ)/8 ≤ ∑ j, f (y j)} ∪
    {y | (M:ℝ)/8 ≤ ∑ j, -f (y j)}) ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm))
  intro y hy
  simp only [mem_union,mem_ofPred_eq,Finset.sum_neg_distrib]
  exact le_abs.mp hy

lemma report_tail (M : ℕ) [NeZero M] :
    ((reportLaw M).map lift).real {s | 1/64 ≤ s^2} ≤ 4 * Real.exp (-((M:ℝ)/1152)) := by
  have hM : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hs : MeasurableSet {s : ℝ | 1/64 ≤ s^2} :=
    measurableSet_le measurable_const (measurable_id.pow_const 2)
  rw [Measure.real_def,Measure.map_apply measurable_lift hs,reportLaw,Measure.map_apply
    measurable_report (measurable_lift hs),← Measure.real_def]
  have hre := continuous_re_eTurn
  have him := continuous_im_eTurn
  have i₁ : Integrable fun u : UnitAddCircle => (eTurn u).re := integrable_of_continuous hre
  have i₂ : Integrable fun u : UnitAddCircle => (eTurn u).re ^ 2 :=
    integrable_of_continuous (hre.pow 2)
  have i₃ : Integrable fun u : UnitAddCircle => (eTurn u).im := integrable_of_continuous him
  have i₄ : Integrable fun u : UnitAddCircle => (eTurn u).re * (eTurn u).im :=
    integrable_of_continuous (hre.mul him)
  have i₅ : Integrable fun u : UnitAddCircle => 2 * (eTurn u).re ^ 2 + (eTurn u).re :=
    (i₂.const_mul _).add i₁
  have cX : Continuous fun u : UnitAddCircle => 2 * (eTurn u).re - 1 :=
    (continuous_const.mul hre).sub continuous_const
  have cY : Continuous fun u : UnitAddCircle => 2 * (eTurn u).im := continuous_const.mul him
  have hX : ∫ u, (2 * (eTurn u).re - 1) ∂(phaseLaw 0) = 0 := by
    rw [integral_phaseLaw]
    have e : ∀ u : UnitAddCircle, (1 + (eTurn u).re) * (2 * (eTurn u).re - 1) =
        2 * (eTurn u).re ^ 2 + (eTurn u).re - 1 := fun u => by ring
    simp only [e]
    rw [integral_sub i₅ (integrable_const _), integral_add (i₂.const_mul _) i₁,
      integral_const_mul, integral_re_sq, integral_re_eTurn]
    simp
  have hY : ∫ u, (2 * (eTurn u).im) ∂(phaseLaw 0) = 0 := by
    rw [integral_phaseLaw]
    have e : ∀ u : UnitAddCircle, (1 + (eTurn u).re) * (2 * (eTurn u).im) =
        2 * (eTurn u).im + 2 * ((eTurn u).re * (eTurn u).im) := fun u => by ring
    simp only [e]
    rw [integral_add (i₃.const_mul _) (i₄.const_mul _), integral_const_mul, integral_const_mul,
      integral_im_eTurn, integral_re_mul_im]
    simp
  have e : ∀ y : Fin M → UnitAddCircle, ‖∑ j : Fin M, (2 * eTurn (y j) - 1)‖ ^ 2 =
      (∑ j, (2 * (eTurn (y j)).re - 1)) ^ 2 + (∑ j, 2 * (eTurn (y j)).im) ^ 2 := fun y => by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    simp [sq]
  have hx := phase_tail cX (fun u => abs_le.mpr (by
    constructor <;> nlinarith [re_sq_add_im_sq u, sq_nonneg (eTurn u).im])) hX M
  have hy := phase_tail cY (fun u => abs_le.mpr (by
    constructor <;> nlinarith [re_sq_add_im_sq u, sq_nonneg (eTurn u).re])) hY M
  have hand := add_le_add hx hy
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (hand.trans_eq (by ring)))
  intro y hz
  change 1/64 ≤ lift (report y)^2 at hz
  simp only [mem_union,mem_ofPred_eq]
  by_contra! h
  have h1 := sq_lt_sq.mpr (h.1.trans_le (le_abs_self _))
  have h2 := sq_lt_sq.mpr (h.2.trans_le (le_abs_self _))
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_eTurn_report_sub_one_le y) 2
  rw [mul_pow,e] at h3
  have h4 := (hz.trans (lift_sq_le _)).trans (div_le_div_of_nonneg_right h3 (by norm_num))
  field_simp at h4
  nlinarith

end BoseGas2D.Planar.Currents

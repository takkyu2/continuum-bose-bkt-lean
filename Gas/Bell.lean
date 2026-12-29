module

public import Gas.Orthogonality

/-! # Gaussian masses on the fundamental angular square -/

@[expose] public section
noncomputable section

open MeasureTheory Set Real

namespace BoseGas2D.Gas.Fourier

def size (z : ℝ × ℝ) := z.1^2 + z.2^2
def bell (A : ℝ) (z : ℝ × ℝ) := Real.exp (-A * size z)

variable {A B : ℝ}

lemma square_mem : ∀ᵐ z ∂square, |z.1| ≤ π ∧ |z.2| ≤ π := by
  have h : ∀ᵐ x ∂axis, |x| ≤ π := (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono
    fun x hx => abs_le.mpr ⟨hx.1.le,hx.2⟩
  exact (Measure.quasiMeasurePreserving_fst.ae h).and
    (Measure.quasiMeasurePreserving_snd.ae h)

lemma factor (A : ℝ) (z : ℝ × ℝ) :
    bell A z = Real.exp (-A*z.1^2) * Real.exp (-A*z.2^2) := by
  rw [bell,size,mul_add,Real.exp_add]

lemma int_bell (hA : 0 < A) : Integrable (bell A) square := by
  simp_rw [funext (factor A)]
  have h : Integrable (fun x => Real.exp (-A*x^2)) axis := (integrable_exp_neg_mul_sq hA).restrict
  exact h.mul_prod h

lemma bell_sq (A : ℝ) :
    (∫ z, bell A z ∂square) = (∫ x, Real.exp (-A*x^2) ∂axis)^2 := by
  simp_rw [factor]
  rw [square,integral_prod_mul (fun x => Real.exp (-A*x^2)) (fun y => Real.exp (-A*y^2)),sq]

lemma upper (hA : 0 < A) : (∫ z, bell A z ∂square) ≤ π/A := by
  rw [bell_sq,axis]
  have h := setIntegral_le_integral (s := Ioc (-π) π) (integrable_exp_neg_mul_sq hA)
    (.of_forall fun _ => (Real.exp_pos _).le)
  rw [integral_gaussian] at h
  exact (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) h 2).trans_eq
    (Real.sq_sqrt (by positivity))

lemma axis_lower (hB : 1 ≤ B) :
    (√B)⁻¹ * Real.exp (-2) ≤ ∫ x, Real.exp (-(2*B)*x^2) ∂axis := by
  have hb := one_pos.trans_le hB
  have hh : 1 ≤ √B := Real.one_le_sqrt.mpr hB
  have hl := inv_le_one_of_one_le₀ hh
  have h : (Ioc 0 (√B)⁻¹) ⊆ Ioc (-π) π :=
    Ioc_subset_Ioc (by linarith [pi_pos]) (by linarith [pi_gt_three])
  have hi := integrable_exp_neg_mul_sq (by positivity : 0 < 2*B)
  unfold axis
  refine le_trans ?_ (setIntegral_mono_set hi.integrableOn (.of_forall fun _ =>
    (Real.exp_pos _).le) (.of_forall fun _ => @h _))
  have he : (√B)⁻¹ * Real.exp (-2) = ∫ _ : ℝ in Ioc 0 (√B)⁻¹, Real.exp (-2) := by
    rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left (by positivity),smul_eq_mul]
  rw [he]
  refine setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn
    measurableSet_Ioc fun x hx => Real.exp_le_exp.mpr ?_
  have hs := pow_le_pow_left₀ hx.1.le hx.2 2
  rw [inv_pow,Real.sq_sqrt hb.le] at hs
  rw [← one_div] at hs
  linarith [(le_div_iff₀ hb).mp hs]

lemma lower (hB : 1 ≤ B) : Real.exp (-4) / B ≤ ∫ z, bell (2*B) z ∂square := by
  have hb := one_pos.trans_le hB
  rw [bell_sq]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (axis_lower hB) 2)
  rw [mul_pow,inv_pow,Real.sq_sqrt hb.le,sq (Real.exp _),← Real.exp_add]
  norm_num [div_eq_mul_inv,mul_comm]

end BoseGas2D.Gas.Fourier

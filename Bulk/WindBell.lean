module

public import Bulk.WindCube

/-! # Gaussian integrals over a cube of twists -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cube

open MeasureTheory Set Real
open BoseGas2D.Gas.Fourier (axis axis_lower square square_mem)

def size (z : Coord) := z.1.1^2 + z.1.2^2 + z.2^2
def bell (A : ℝ) (z : Coord) := Real.exp (-A * size z)

variable {A B : ℝ}

lemma cube_mem : ∀ᵐ z ∂cube, (|z.1.1| ≤ π ∧ |z.1.2| ≤ π) ∧ |z.2| ≤ π := by
  have h : ∀ᵐ x ∂axis, |x| ≤ π := (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono
    fun x hx => abs_le.mpr ⟨hx.1.le,hx.2⟩
  exact (Measure.quasiMeasurePreserving_fst.ae square_mem).and
    (Measure.quasiMeasurePreserving_snd.ae h)

lemma factor (A : ℝ) (z : Coord) :
    bell A z = BoseGas2D.Gas.Fourier.bell A z.1 * Real.exp (-A*z.2^2) := by
  rw [bell,size,mul_add,Real.exp_add]
  rfl

lemma int_bell (hA : 0 < A) : Integrable (bell A) cube := by
  simp_rw [funext (factor A)]
  have h : Integrable (fun x => Real.exp (-A*x^2)) axis := (integrable_exp_neg_mul_sq hA).restrict
  exact (BoseGas2D.Gas.Fourier.int_bell hA).mul_prod h

lemma bell_cubed (A : ℝ) :
    (∫ z, bell A z ∂cube) = (∫ x, Real.exp (-A*x^2) ∂axis)^3 := by
  simp_rw [factor]
  rw [cube,integral_prod_mul (BoseGas2D.Gas.Fourier.bell A) (fun y => Real.exp (-A*y^2)),
    BoseGas2D.Gas.Fourier.bell_sq]
  ring

lemma upper (hA : 0 < A) : (∫ z, bell A z ∂cube) ≤ (√(π/A))^3 := by
  rw [bell_cubed,axis]
  have h := setIntegral_le_integral (s := Ioc (-π) π) (integrable_exp_neg_mul_sq hA)
    (.of_forall fun _ => (Real.exp_pos _).le)
  rw [integral_gaussian] at h
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) h 3

lemma lower (hB : 1 ≤ B) :
    Real.exp (-6) / (√B)^3 ≤ ∫ z, bell (2*B) z ∂cube := by
  have hb := one_pos.trans_le hB
  rw [bell_cubed]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (axis_lower hB) 3)
  rw [mul_pow,inv_pow,← Real.exp_nat_mul]
  norm_num [div_eq_mul_inv,mul_comm]

end Bulk.Cube

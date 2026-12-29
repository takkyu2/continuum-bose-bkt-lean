module

public import Gas.Bell

/-! # Orthogonality on the three-dimensional cube -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cube

open MeasureTheory Set Real
open BoseGas2D.Gas.Fourier (axis axis_cos axis_sin cos_int sin_int)

abbrev Coord := (ℝ × ℝ) × ℝ
def cube := BoseGas2D.Gas.Fourier.square.prod axis
instance : IsFiniteMeasure cube := by unfold cube; infer_instance

def area := (2*π)^3
lemma area_pos : 0 < area := by unfold area; positivity

def mode (w : Fin 3 → ℤ) (z : Coord) :=
  z.1.1 * w 0 + z.1.2 * w 1 + z.2 * w 2

lemma orth (w : Fin 3 → ℤ) :
    (∫ z, Real.cos (mode w z) ∂cube) = if w = 0 then area else 0 := by
  let v : Fin 2 → ℤ := ![w 0,w 1]
  let f (x : ℝ × ℝ) := Real.cos (BoseGas2D.Gas.Fourier.mode v x)
  let g (x : ℝ × ℝ) := Real.sin (BoseGas2D.Gas.Fourier.mode v x)
  have hf : Integrable f BoseGas2D.Gas.Fourier.square :=
    Integrable.of_bound (by unfold f BoseGas2D.Gas.Fourier.mode;fun_prop) 1 (.of_forall fun x => by
      rw [Real.norm_eq_abs];exact abs_cos_le_one _)
  have hg : Integrable g BoseGas2D.Gas.Fourier.square :=
    Integrable.of_bound (by unfold g BoseGas2D.Gas.Fourier.mode;fun_prop) 1 (.of_forall fun x => by
      rw [Real.norm_eq_abs];exact abs_sin_le_one _)
  have ha (z : Coord) : Real.cos (mode w z) =
      f z.1 * Real.cos (z.2*w 2) - g z.1 * Real.sin (z.2*w 2) := Real.cos_add _ _
  simp_rw [ha]
  rw [cube,integral_sub (hf.mul_prod (cos_int (w 2))) (hg.mul_prod (sin_int (w 2))),
    integral_prod_mul f (fun x : ℝ => Real.cos (x*w 2)),
    integral_prod_mul g (fun x : ℝ => Real.sin (x*w 2)),axis_cos,axis_sin,mul_zero,sub_zero]
  unfold f
  rw [BoseGas2D.Gas.Fourier.orth]
  by_cases hw : w = 0
  · have h : v = 0 := by ext i; fin_cases i <;> simp [v,hw]
    simp only [if_pos h,if_pos hw,hw,Pi.zero_apply,if_true,area,BoseGas2D.Gas.Fourier.area]
    ring
  rw [if_neg hw]
  by_cases hv : v = 0
  · have h : w 2 ≠ 0 := by
      intro he
      have h₀ : w 0 = 0 := congrFun hv 0
      have h₁ : w 1 = 0 := congrFun hv 1
      exact hw (by ext i; fin_cases i <;> simp [h₀,h₁,he])
    simp [h]
  simp [hv]

end Bulk.Cube

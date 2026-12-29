module

public import Bulk.DilatePair
public import Bulk.LocalRequirement
public import Bulk.LocalHits

/-! # Rescaling a prescribed interaction profile -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dilate

open MeasureTheory Module Set
open scoped ENNReal Pointwise

variable {b L t T ρ : ℝ} {n : ℕ} {v w : Space → ℝ≥0∞}

def law (w : Space → ℝ≥0∞) (g ρ : ℝ) (x : Space) : ℝ≥0∞ :=
  ENNReal.ofReal (g/ρ) * w x

def inner (w : Space → ℝ≥0∞) (b g : ℝ) (x : Space) : ℝ≥0∞ :=
  ENNReal.ofReal (g/b^5) * w (b⁻¹ • x)

variable {g R A : ℝ}

theorem repulsive (hv : IsRepulsive v) (hg : 0 < g) (hρ : 0 < ρ) :
    IsRepulsive (law v g ρ) := by
  obtain ⟨A,hA,hmax⟩ := hv.bounded
  obtain ⟨R,hR,hmin⟩ := hv.finite_range
  refine ⟨hv.measurable.const_mul _,fun z => by rw [law,law,hv.even],
    ⟨g/ρ*A,by positivity,fun z => ?_⟩,⟨R,hR,fun z hz => by rw [law,hmin z hz,mul_zero]⟩⟩
  rw [law,ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (hmax z) _

theorem scale_law (hb : 0 < b) (hg : 0 < g) (hρ : 0 < ρ) (v : Space → ℝ≥0∞) :
    related b (law v g ρ) (Local.scaled (inner v b g) (ρ/b^3)) := by
  intro x
  rw [Local.scaled,inner,inv_smul_smul₀ hb.ne',law,← mul_assoc,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    show 1 / (ρ/b^3) * (g/b^5) = (b^2)⁻¹ * (g/ρ) by field_simp]

theorem inner_bound (hb : 0 < b) (hg : 0 < g) (hA : 0 < A)
    (hmax : ∀ x, v x ≤ ENNReal.ofReal A) (hsize : g ≤ b^5 / A) (x : Space) :
    inner v b g x ≤ 1 := by
  refine (mul_le_mul_right (hmax _) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_one]
  rw [le_div_iff₀ hA] at hsize
  rw [div_mul_eq_mul_div,div_le_one (by positivity)]
  exact hsize

theorem inner_support (hb : 0 < b) (hr : ∀ x, R < ‖x‖ → v x = 0) (hR : b*R ≤ 1)
    (g : ℝ) (x : Space) (hx : 1 < ‖x‖) : inner v b g x = 0 := by
  rw [inner,hr _ ?_,mul_zero]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← div_eq_inv_mul,lt_div_iff₀ hb]
  linarith

end Bulk.Dilate

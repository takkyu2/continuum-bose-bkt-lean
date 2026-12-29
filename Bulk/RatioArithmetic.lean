module

public import Bulk.RatioScalar

/-! # Converting the quadratic inequality into an increment bound -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.AddOne

open MeasureTheory Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T d D z : ℝ} {n m j : ℕ}

lemma slope {X Y Z J : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hz : 0 < z) (hD : 0 ≤ D) (hJ : Y ≤ J*Z)
    (h : ∀ a : ℝ, 0 ≤ a → ENNReal.ofReal (2*a) * ENNReal.ofReal Y ≤
      ENNReal.ofReal X + ENNReal.ofReal (1/z) * ENNReal.ofReal Y +
      ENNReal.ofReal (a^2*(1+D/z)) * ENNReal.ofReal Z) :
    Y/Z ≤ X/Y + (1+D*J)/z := by
  let a := Y/Z
  have ha : 0 < a := div_pos hY hZ
  have hh := h a ha.le
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add hX.le (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh
  have he : a*Z = Y := div_mul_cancel₀ _ hZ.ne'
  have hx : a^2 * (1+D/z) * Z = a * (1+D/z) * Y := by
    conv_rhs => rhs;rw [← he]
    ring
  rw [hx] at hh
  have h₁ : a ≤ J := (div_le_iff₀ hZ).mpr hJ
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ D/z by positivity)) hY.le
  change a ≤ _
  rw [← sub_le_iff_le_add,le_div_iff₀ hY]
  simp only [div_eq_mul_inv] at hh h₂ ⊢
  linarith only [hh,h₂]

end Bulk.AddOne

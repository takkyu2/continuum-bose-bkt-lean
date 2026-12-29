module

public import Bulk.RatioTotal

/-! # The scalar comparison for the two insertion identities -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.AddOne

open MeasureTheory Finset BoseGas2D.Gas
open scoped ENNReal Nat
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {M : S → S → ℝ≥0∞} {E : S → S → ℝ}

lemma tangent {a b D z m : ℝ} (hm : 0 ≤ m) (hz : 0 < z) (hb : z ≤ b) (hD : 0 ≤ D) :
    2*a ≤ m * (b+D)⁻¹ + 1/z + (a^2*(1+D/z)) * (b * (m+1)⁻¹) := by
  have hp := hz.trans_le hb
  have h₁ : (b+D)⁻¹ ≤ 1/z := by
    rw [one_div]; gcongr; linarith
  have h₂ : b+D ≤ (1+D/z)*b := by
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (by rw [div_mul_eq_mul_div,le_div_iff₀ hz]; gcongr)
  calc
    _ ≤ (m+1)*(b+D)⁻¹ + a^2*((b+D)*(m+1)⁻¹) := by
      field_simp
      nlinarith only [sq_nonneg (m+1 - a*(b+D))]
    _ ≤ _ := by
      rw [add_mul m,one_mul,show a^2 * (1+D/z) * (b * (m+1)⁻¹) =
        a^2 * (((1+D/z)*b)*(m+1)⁻¹) by ring]
      exact add_le_add (add_le_add le_rfl h₁) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h₂ (by positivity)) (sq_nonneg _))

lemma tangent_pos {m b : ℝ≥0∞} (hm : m ≠ ∞) (hf : b ≠ ∞)
    {D z : ℝ} (hz : 0 < z) (hb : ENNReal.ofReal z ≤ b) (hD : 0 ≤ D) (a : ℝ) :
    ENNReal.ofReal (2*a) ≤ m * (b+ENNReal.ofReal D)⁻¹ + ENNReal.ofReal (1/z) +
      ENNReal.ofReal (a^2*(1+D/z)) * (b * (m+1)⁻¹) := by
  have hb' := (ENNReal.ofReal_le_iff_le_toReal hf).mp hb
  have hx := ENNReal.ofReal_le_ofReal (tangent (a:=a) (ENNReal.toReal_nonneg (a:=m)) hz hb' hD)
  have hp := hz.trans_le hb'
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_mul (by positivity : 0 ≤ a^2*(1+D/z)),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_add hp.le hD,
    ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal hm, ENNReal.ofReal_toReal hf] at hx
  exact hx

end Bulk.AddOne

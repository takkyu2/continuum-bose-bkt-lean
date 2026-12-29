module

public import Bulk.ShiftUniform

/-! # The window for pinning from a volume-order threshold -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Classical
open scoped ENNReal
open Bulk.Cut

variable {a c C D X H r : ℝ}

lemma log_imp (ha : 0 < a) (hc : 0 < c) (hC : 0 < C) (hD : 0 < D)
    (hX : 1 ≤ X) (h : (D/(c * Real.exp (-(C*H))))^2 ≤ X)
    (hr : r^2 ≤ min (a^2) (1/C) * X * Real.log X) :
    r ≤ a*X ∧
    D/X^3 ≤ c * Real.exp (-(C*(H+r^2/X))) / (Real.sqrt X)^3 := by
  have hx := one_pos.trans_le hX
  have hl := Real.log_nonneg hX
  have hs : 0 < Real.sqrt X := by positivity
  have hr' : r^2 ≤ a^2*X*X := hr.trans (by
    have : Real.log X ≤ X := by linarith [Real.log_le_sub_one_of_pos hx]
    gcongr
    exact min_le_left _ _)
  have hr'' : r^2 ≤ (1/C)*X*Real.log X := hr.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hx.le) hl)
  have he : C*(r^2/X) ≤ Real.log X := by
    field_simp at hr'' ⊢
    linarith
  refine ⟨le_of_sq_le_sq (by nlinarith only [hr',show (a*X)^2 = a^2*X*X by ring]) (by positivity),?_⟩
  have he' : 1/X ≤ Real.exp (-(C*(r^2/X))) := by
    rw [Real.exp_neg,one_div,inv_le_inv₀ hx (by positivity)]
    exact (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log hx)
  rw [mul_add,neg_add,Real.exp_add,← mul_assoc]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ c*Real.exp (-(C*H)))) (by positivity))
  have hu := (Real.le_sqrt (by positivity) hx.le).mpr h
  rw [div_le_iff₀ (by positivity)] at hu
  rw [show X^3 = (Real.sqrt X)^3 * X * Real.sqrt X by
    rw [mul_right_comm,← pow_succ,show (3+1:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hx.le];ring]
  field_simp
  linarith

end Bulk.RelayShift

module

public import Bulk.TwistGood

/-! # Circular prediction for the cubic cut -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal

variable {n M : ℕ} [NeZero n] {p d : ℝ}

open Bulk.Cubic BoseGas2D.Gas.Phase

def charge (M b : ℕ) (z : Space) (a : Fin 3) (m : Mask n) : ℝ :=
  if good M z a m then 1 - rate (pole z a) ^ (b*(n/2)) else 0

theorem charge_bounds {z : Space} {a : Fin 3} (hz : |z a| ≤ 1/2) (M b : ℕ) (m : Mask n) :
    0 ≤ charge M b z a m ∧ charge M b z a m ≤ 1 - rate (pole z a) ^ (b*(n/2)) := by
  obtain ⟨h₁,h₂⟩ := rate_bounds (show |pole z a 0| ≤ 1/2 by simpa using hz)
  have := sub_nonneg.mpr (pow_le_one₀ h₁ h₂ (n := b*(n/2)))
  unfold charge
  split_ifs <;> simp [this]

def angular (M b : ℕ) (z : Space) (a : Fin 3) (hz : |z a| ≤ 1/2) : Bulk.Test (M*b) where
  z := z
  jump _ _ := 0
  still _ := rfl
  pay := loss
  meas := measurable_loss
  nonneg := loss_nonneg
  zero := by simp [loss,wave_zero]
  minimum := loss_min
  budget := charge M b z a
  pos m := (charge_bounds hz M b m).1
  valid := by
    intro n _ m g
    simp only [Bulk.Phase.lineSum,zero_mul,sum_const_zero,add_zero]
    unfold charge
    split_ifs with h
    · have he := stack_damp m z a hz h b (fun d => wave (-g d)) (fun d => norm_wave _)
      rw [Complex.re_sum] at he
      simp only [loss,sub_eq_add_neg,wave_add,sum_add_distrib,sum_neg_distrib,sum_const,card_univ,
        nsmul_eq_mul,mul_one]
      linarith
    · rw [mul_zero]
      exact sum_nonneg fun _ _ => loss_nonneg _

end Bulk.Vector

module

public import Bulk.Physical

/-! # Periodization and stability of the interaction -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dilate

open MeasureTheory Module Set
open scoped ENNReal Pointwise

variable {b L t T ρ : ℝ} {n : ℕ} {v w : Space → ℝ≥0∞}

open Kernel

def related (b : ℝ) (v w : Space → ℝ≥0∞) : Prop :=
  ∀ x : Space, w (b • x) = ENNReal.ofReal ((b^2)⁻¹) * v x

theorem shift (b L : ℝ) (u : Fin 3 → ℤ) :
    period (b*L) u = b • period L u := by
  ext i
  simp [period,mul_assoc]

theorem shifted_pair (hv : IsRepulsive v) (hw : IsRepulsive w)
    (h : related b v w) (L : ℝ) (x : Space) :
    pairValue w (b*L) (b • x) = ENNReal.ofReal ((b^2)⁻¹) * pairValue v L x := by
  rw [pairValue_eq hw.even, pairValue_eq hv.even, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => by rw [shift,← smul_add,h _]

theorem shifted_energy (hb : 0 < b) (hv : IsRepulsive v) (hw : IsRepulsive w)
    (h : related b v w) (hL : 0 < L) (X : Fin n → Space) :
    energy w (b*L) (cutoff hw (mul_pos hb hL)) (b • X) =
      (b^2)⁻¹ * energy v L (cutoff hv hL) X := by
  have hv' (x : Space) : pairValue v L x ≤ (cutoff hv hL : ℝ≥0∞) := (has_height hv hL).choose_spec x
  have hw' (x : Space) : pairValue w (b*L) x ≤ (cutoff hw (mul_pos hb hL) : ℝ≥0∞) :=
    (has_height hw (mul_pos hb hL)).choose_spec x
  rw [energy,energy,mul_left_comm ((b^2)⁻¹)]
  refine congrArg (fun a : ℝ => 2⁻¹ * a) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [mul_zero]
  · rw [min_eq_left (hw' _),min_eq_left (hv' _),Pi.smul_apply,Pi.smul_apply,← smul_sub,
      shifted_pair hv hw h,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]

end Bulk.Dilate

module

public import Bulk.RatioInsert
public import Bulk.RatioBudget

/-! # Two one-sided insertion identities with inverse weights -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.AddOne

open MeasureTheory Finset BoseGas2D.Gas
open scoped ENNReal Nat
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {M : S → S → ℝ≥0∞} {E : S → S → ℝ}

theorem first (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (hs : ∀ x y, E x y = E y x)
    {D : ℝ≥0∞} (n : ℕ)
    (hB : ∀ (v : Fin n → S) (u : Fin 1 → S),
      budget ν M E v ≤ budget ν M E (Sum.elim u v) + D) :
    total ν M E (n+1) (fun m b => m * (b+D)⁻¹) ≤ part ν M E n := by
  rw [erase (f:=fun _ b => (b+D)⁻¹),← total_one hM hE]
  refine mul_le_mul_right (sum_le_sum fun π _ => ?_) _
  rw [split hM hE hs _ (fun _ => by fun_prop),slice]
  refine lintegral_mono fun v => mul_le_mul_right ?_ _
  refine (lintegral_mono (fun u => mul_le_mul_right (ENNReal.inv_le_inv.mpr (hB v u)) _)).trans ?_
  have hp := measurable_pi_apply (0 : Fin 1) (X := fun _ => S)
  erw [lintegral_mul_const _ ((price_meas hM hE v).comp hp), singleton hM hE]
  exact ENNReal.mul_inv_le_one _

theorem second (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (hs : ∀ x y, E x y = E y x) (n : ℕ) :
    total ν M E n (fun m b => b * (m+1)⁻¹) ≤ part ν M E (n+1) := by
  have hi : total ν M E (n+1) (fun m _ => m * m⁻¹) ≤ part ν M E (n+1) := by
    rw [← total_one hM hE]
    refine mul_le_mul_right (sum_le_sum fun π _ => ?_) _
    exact lintegral_mono fun v => mul_le_mul_right (ENNReal.mul_inv_le_one _) _
  rw [erase (f:=fun m _ => m⁻¹)] at hi
  refine le_trans ?_ hi
  refine mul_le_mul_right (sum_le_sum fun π _ => ?_) _
  rw [split hM hE hs _ (fun _ => measurable_const),slice]
  refine lintegral_mono fun v => mul_le_mul_right ?_ _
  have hp := measurable_pi_apply (0 : Fin 1) (X := fun _ => S)
  erw [lintegral_mul_const _ ((price_meas hM hE v).comp hp),singleton hM hE]

end Bulk.AddOne

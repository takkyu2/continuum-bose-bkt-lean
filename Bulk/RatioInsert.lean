module

public import Bulk.RatioErase

/-! # Conditioning on the removed one-cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.AddOne

open MeasureTheory Finset BoseGas2D.Gas
open scoped ENNReal Nat
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {M : S → S → ℝ≥0∞} {E : S → S → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma singleton (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) (v : ι → S) :
    ∫⁻ u : Fin 1 → S, price M E v (u 0) ∂Measure.pi (fun _ => ν) = budget ν M E v := by
  have hp := measurable_pi_apply (0 : Fin 1) (X := fun _ => S)
  erw [LoopBounds.lintegral_pi_succ ((price_meas hM hE v).comp hp)]
  simp only [LoopBounds.lintegral_pi_zero,Function.comp_apply,Fin.cons_zero]
  rfl

lemma split (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (hs : ∀ x y, E x y = E y x) (f : Stat) (hf : ∀ m, Measurable (f m)) (π : Perm ι) :
    slice ν M E f (sumCongr (finRotate 1) π) =
      ∫⁻ v, base M E π v *
        (∫⁻ u : Fin 1 → S, price M E v (u 0) * f (count π + 1) (budget ν M E (Sum.elim u v))
          ∂Measure.pi (fun _ => ν)) ∂Measure.pi (fun _ => ν) := by
  have hw : Measurable fun v => base M E (sumCongr (finRotate 1) π) v *
      f (count (sumCongr (finRotate 1) π)) (budget ν M E v) :=
    (base_meas hM hE _).mul ((hf _).comp (budget_meas hM hE))
  rw [slice,lintegral_sum_type hw]
  refine lintegral_congr fun v => ?_
  have hu : Measurable fun u : Fin 1 → S => (Sum.elim u v : Fin 1 ⊕ ι → S) := by
    refine measurable_pi_iff.mpr fun i => ?_
    cases i with
    | inl i => exact measurable_pi_apply i
    | inr i => exact measurable_const
  have hp := measurable_pi_apply (0 : Fin 1) (X := fun _ => S)
  have hm := (price_meas hM hE v).comp hp
  have hb := (budget_meas (ν:=ν) hM hE).comp hu
  have hfinal : Measurable fun u : Fin 1 → S =>
      price M E v (u 0) * f (count π+1) (budget ν M E (Sum.elim u v)) :=
    hm.mul ((hf (count π+1)).comp hb)
  rw [← lintegral_const_mul _ hfinal]
  refine lintegral_congr fun u => ?_
  rw [base_extend hs,count_extend,mul_assoc]

end Bulk.AddOne

module

public import Bulk.ShoreLift

/-! # Folding preserves a spatially weighted event on actual particle labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shore
open MeasureTheory Finset
open scoped ENNReal Nat
variable {Y : ℕ → ℝ → ℝ≥0∞} {Z : ℕ → ℝ≥0∞} {P : ℕ → ℝ}
  {a b t q L r x D ε C T : ℝ} {B n k i m j : ℕ} {v : Space → ℝ≥0∞}
open Filter Topology Limit
open BoseGas2D.Gas (links pairSum)
variable {f : Space → ℝ}

open Unfold in
theorem fold_event {h : ℝ} (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (hf : Measurable f) (hp : ∀ x u, f (x+period L u) = f x)
    (m j : ℕ) (π : Perm (Fin n)) :
    mass (planeLegs L j) (fun w w' => ∑' u, liftKernel L h u w w') (legEnergy v L h m) B (start f) a π =
      mass (cellLegs L j) (legKernel (periodicHeat L h)) (legEnergy v L h m) B (start f) a π := by
  have hq := measurable_ofReal_periodicHeat hL hh
  set c : (Fin (j + 1) → Space) → (Fin (j + 1) → Space) → ℝ≥0∞ := fun w w' =>
    ENNReal.ofReal (periodicHeat L h (w' 0 - w (Fin.last j))) with hc
  have hcp : ∀ (a a' : Fin (j + 1) → Fin 3 → ℤ) (w w' : Fin (j + 1) → Space),
      c (fun k => w k + period L (a k)) (fun k => w' k + period L (a' k)) = c w w' := by
    intro a a' w w'
    simp only [hc]
    rw [← periodicHeat_add_period L h (w' 0 - w (Fin.last j)) (a' 0 - a (Fin.last j)), period_sub]
    congr 2
    abel
  unfold mass dens
  simp_rw [links,tsum_liftKernel hL hh,legKernel_split _,Finset.prod_mul_distrib,mul_assoc]
  refine fold_family (fun (a : Fin (j + 1) → Fin 3 → ℤ) (w : Fin (j + 1) → Space) k =>
    w k + period L (a k)) (fun _ => 0) (fun w => by simp [period_zero])
    (measurable_steps (by fun_prop) j) (measurable_steps hq j)
    (fun G hG hp => fold_leg hL hh j hG hp) n ?_ fun a w => ?_
  · refine Measurable.mul ?_ (Measurable.mul
      (Real.measurable_exp.comp (Unfold.measurable_pairSum hv L h m).neg).ennreal_ofReal
      ((gate_meas a).comp (total_meas (start_meas hf j) B π)))
    exact Finset.measurable_fun_prod _ fun i _ => hq.comp (by fun_prop)
  · have hτ : total B (start f) π (fun i k => w i k + period L (a i k)) =
        total B (start f) π w := by simp [total,score,start,hp]
    rw [pairSum_add_period,hτ]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    exact hcp (a i) (a (π i)) (w i) (w (π i))

end Bulk.Shore

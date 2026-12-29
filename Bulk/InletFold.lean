module

public import Bulk.InletRow
public import Bulk.ShoreFold

/-! # Unfolding a periodic test on every leg of a time grid -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inlet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Estuary
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}
open BoseGas2D.Gas (links pairSum)

def Stable (L : ℝ) (F : Paths n j → ℝ≥0∞) :=
  ∀ (w : Paths n j) (a : Fin n → Fin (j+1) → Fin 3 → ℤ),
    F (fun i k => w i k + period L (a i k)) = F w

open Unfold in
theorem fold (hv : Measurable v) (hL : 0 < L) (hh : 0 < h)
    {F : Paths n j → ℝ≥0∞} (hf : Measurable F) (hp : Stable L F)
    (m : ℕ) (π : Perm (Fin n)) :
    (∫⁻ Y, Shore.dens (fun w w' => ∑' u, liftKernel L h u w w') (legEnergy v L h m) π Y *
      F Y ∂Measure.pi fun _ => planeLegs L j) =
    (∫⁻ Y, Shore.dens (legKernel (periodicHeat L h)) (legEnergy v L h m) π Y *
      F Y ∂Measure.pi fun _ => cellLegs L j) := by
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
  unfold Shore.dens
  simp_rw [links,tsum_liftKernel hL hh,legKernel_split _,Finset.prod_mul_distrib,mul_assoc]
  refine fold_family (fun (a : Fin (j + 1) → Fin 3 → ℤ) (w : Fin (j + 1) → Space) k =>
    w k + period L (a k)) (fun _ => 0) (fun w => by simp [period_zero])
    (measurable_steps (by fun_prop) j) (measurable_steps hq j)
    (fun G hG hp => fold_leg hL hh j hG hp) n ?_ fun a w => ?_
  · refine Measurable.mul ?_ (Measurable.mul
      (Real.measurable_exp.comp (Unfold.measurable_pairSum hv L h m).neg).ennreal_ofReal
      hf)
    exact Finset.measurable_fun_prod _ fun i _ => hq.comp (by fun_prop)
  · rw [pairSum_add_period,hp w a]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    exact hcp (a i) (a (π i)) (w i) (w (π i))

end Bulk.Inlet

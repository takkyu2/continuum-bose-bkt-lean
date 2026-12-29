-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Adapted from UnfoldFold and GasLimit to preserve individual permutations, 2026.
module

public import Gas.TagSorted
public import Bulk.GasLimitPartition
import Bulk.Unfold
import Bulk.UnfoldFold

/-! # The projection to the torus and the mesh limit commute with marking a permutation -/

@[expose] public section
noncomputable section

open MeasureTheory Equiv Filter Topology
open scoped ENNReal Nat

open BoseGas2D.Gas (links part pairSum)
open BoseGas2D.Gas (orbit)
open BoseGas2D.Gas.Tag (sector sorted sector_map relabel mem size)
namespace Bulk

namespace Tag

variable {v : Space → ℝ≥0∞} {L T h t : ℝ} {n : ℕ}

open Unfold in
theorem fold (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (m j : ℕ) (π : Perm (Fin n)) :
    sector (planeLegs L j) (fun w w' => ∑' u, liftKernel L h u w w') (legEnergy v L h m) π =
      sector (cellLegs L j) (legKernel (periodicHeat L h)) (legEnergy v L h m) π := by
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
  unfold sector
  simp_rw [links,tsum_liftKernel hL hh,legKernel_split _,Finset.prod_mul_distrib,mul_assoc]
  refine fold_family (fun (a : Fin (j + 1) → Fin 3 → ℤ) (w : Fin (j + 1) → Space) k =>
    w k + period L (a k)) (fun _ => 0) (fun w => by simp [period_zero])
    (measurable_steps (by fun_prop) j) (measurable_steps hq j)
    (fun G hG hp => fold_leg hL hh j hG hp) n ?_ fun a w => ?_
  · refine Measurable.mul ?_
      (Real.measurable_exp.comp (Unfold.measurable_pairSum hv L h m).neg).ennreal_ofReal
    exact Finset.measurable_fun_prod _ fun i _ => hq.comp (by fun_prop)
  · rw [pairSum_add_period]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    exact hcp (a i) (a (π i)) (w i) (w (π i))

open Limit

abbrev Kernel (n : ℕ) := (Fin n → Space) → (Fin n → Space) → ℝ

def weight (L : ℝ) (K : Kernel n) (π : Perm (Fin n)) : ℝ :=
  ∑' u, shiftTrace (cellVol L n) (fun X => X) (fun X => X ∘ π) L K u

theorem weight_nonneg {K : Kernel n} (hK : IsDominated t K) (π : Perm (Fin n)) :
    0 ≤ weight L K π := tsum_nonneg fun u => shiftTrace_nonneg hK u

theorem grid_sector (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    (m j : ℕ) (π : Perm (Fin n)) :
    sector (cellLegs L j) (legKernel (periodicHeat L (1 / T / (j + 1))))
        (legEnergy v L (1 / T / (j + 1)) m) π =
      ENNReal.ofReal (weight L (gridKernel (energy v L m) (1 / T / (j + 1)) j) π) := by
  have := isFiniteMeasure_cellVol hL n
  have ht : 0 < 1 / T := one_div_pos.2 hT
  let h := 1 / T / (j + 1 : ℝ)
  have hh : 0 < h := by unfold h; positivity
  have hu := (isFrame_closed hL n π).tsum_lintegral (isDominated_gridKernel hv L ht m j)
    hL ht isWeight_one fun _ => zero_le_one
  simp only [one_mul, ENNReal.ofReal_one, mul_one] at hu
  rw [← fold hv hL hh,weight,← hu,sector]
  simp_rw [links_tsum_eq,mul_one,← ENNReal.tsum_mul_right]
  erw [lintegral_tsum fun u => ((measurable_prod_liftKernel L h j n π u).mul
    (measurable_expPairSum hv L h m j n)).aemeasurable]
  refine tsum_congr fun u => ?_
  exact (lintegral_gridKernel_eq hv hL hh m j n π u).symm

def mass (L : ℝ) (K : Kernel n) (F : Perm (Fin n) → ℝ) : ℝ :=
  (n ! : ℝ)⁻¹ * ∑ π, F π * weight L K π

theorem mass_nonneg {K : Kernel n} (hK : IsDominated t K) {F : Perm (Fin n) → ℝ}
    (hF : ∀ π, 0 ≤ F π) : 0 ≤ mass L K F :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun π _ => mul_nonneg (hF π) (weight_nonneg hK π))

theorem tendsto_mass (hL : 0 < L) (ht : 0 < t) (F : Perm (Fin n) → ℝ)
    {Ks : ℕ → Kernel n} {K : Kernel n} (hK : ∀ k, IsDominated t (Ks k))
    (hlim : ∀ X Y, Tendsto (fun k => Ks k X Y) atTop (𝓝 (K X Y))) :
    Tendsto (fun k => mass L (Ks k) F) atTop (𝓝 (mass L K F)) := by
  have := isFiniteMeasure_cellVol hL n
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun π _ => Tendsto.const_mul _ ?_)
  simpa only [weight,one_mul] using (isFrame_closed hL n π).tendsto_tsum hL ht isWeight_one hK hlim

theorem grid_mass (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    (m j : ℕ) {F : Perm (Fin n) → ℝ} (hF : ∀ π, 0 ≤ F π) :
    (n ! : ℝ≥0∞)⁻¹ * ∑ π, ENNReal.ofReal (F π) *
      sector (cellLegs L j) (legKernel (periodicHeat L (1 / T / (j + 1))))
        (legEnergy v L (1 / T / (j + 1)) m) π =
      ENNReal.ofReal (mass L (gridKernel (energy v L m) (1 / T / (j + 1)) j) F) := by
  rw [mass,← inv_factorial_mul_ofReal,ENNReal.ofReal_sum_of_nonneg (fun π _ =>
    mul_nonneg (hF π) (weight_nonneg (isDominated_gridKernel hv L (one_div_pos.2 hT) m j) π))]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [grid_sector hv hL hT,ENNReal.ofReal_mul (hF π)]

theorem mass_one (K : Kernel n) : mass L K (fun _ => 1) = closedSum L n (fun _ => 1) K := by
  simp only [mass,weight,closedSum,shiftSum,one_mul]

theorem mean_eq (v : Space → ℝ≥0∞) (L T : ℝ) (F : Perm (Fin n) → ℝ) :
    boseMean v L T n (fun π _ => F π) =
      mass L (planeKernel v L (1 / T)) F / (partitionFunction v L T n 0).re := by
  unfold boseMean mass weight
  simp_rw [tsum_mul_left]
  rfl

end Tag

end Bulk

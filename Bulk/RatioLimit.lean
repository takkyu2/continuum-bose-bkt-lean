module

public import Bulk.RatioArithmetic
public import Bulk.RatioPhysical
public import Bulk.LimitLower
public import Bulk.Continuum
public import Bulk.SlabLimit

/-! # One-sided continuity of the partition function ratios in particle number -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.AddOne

open MeasureTheory Filter Topology Tag LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T d D z : ℝ} {n m j : ℕ}

def increment (v : Space → ℝ≥0∞) (d T : ℝ) :=
  (1+charge v T*insertionCost v d T 1)/rate v d T

lemma increment_pos (v : Space → ℝ≥0∞) (hd : 0 < d) (hT : 0 < T) :
    0 < increment v d T :=
  div_pos (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (charge_nn v hT) (cost_pos hd hT one_pos).le)) (rate_pos _ _ hT)

lemma mesh (hv : IsRepulsive v) (hd : 0 < d) (hT : 0 < T)
    (hL : max 1 (Real.sqrt (1/T)) ≤ L) (hn : ((n+2:ℕ):ℝ) ≤ d*L^3) (m j : ℕ) :
    let Z := fun k : ℕ => Slab.gridTrace L (1/T) (energy v L m (ι:=Fin k)) j
    Z (n+1) / Z (n+2) ≤ Z n / Z (n+1) + increment v d T / L^3 := by
  have hl := one_pos.trans_le ((le_max_left _ _).trans hL)
  have hp (k : ℕ) := Slab.gridTrace_energy_pos (n:=k) hv.measurable hl hT m j
  have hJ := ratio_one hv hd hl hT one_pos m j (n+1) (by rw [one_mul];exact hn)
  rw [Soft.torusPart_eq hv.measurable hl hT,Soft.torusPart_eq hv.measurable hl hT,
    ← ENNReal.ofReal_mul (cost_pos hd hT one_pos).le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (cost_pos hd hT one_pos).le (hp _).le)] at hJ
  have h₁ : ((n+1:ℕ):ℝ) ≤ d*L^3 := (Nat.cast_le.mpr (Nat.le_succ _)).trans hn
  dsimp only
  rw [increment,← div_mul_eq_div_div]
  refine slope (hp n) (hp (n+1)) (hp (n+2)) (mul_pos (rate_pos _ _ hT) (by positivity))
    (charge_nn v hT) hJ (fun a _ => ?_)
  have h := grid hv hd hT hL h₁ m j a
  simpa only [Soft.torusPart_eq hv.measurable hl hT] using h

theorem control (hv : IsRepulsive v) (hd : 0 < d) (hT : 0 < T)
    (hL : max 1 (Real.sqrt (1/T)) ≤ L) (hn : ((n+2:ℕ):ℝ) ≤ d*L^3) :
    let Z := fun k => (partitionFunction v L T k 0).re
    Z (n+1) / Z (n+2) ≤ Z n / Z (n+1) + increment v d T / L^3 := by
  have hl := one_pos.trans_le ((le_max_left _ _).trans hL)
  have hz (k : ℕ) := partition_pos hv hl hT k
  have ht := LimitLower.tendsto_fieldTrace hv.measurable hl hT
  refine le_of_tendsto_of_tendsto' ((ht _).div (ht _) (hz _).ne')
    (((ht _).div (ht _) (hz _).ne').add_const _) (fun m => ?_)
  have hg (k : ℕ) : Tendsto (Slab.gridTrace L (1 / T) (energy v L m (ι := Fin k)))
      atTop (𝓝 (fieldTrace v L T m k 0)) := by
    rw [Insertion.fieldTrace_zero]
    exact Slab.tendsto_gridTrace hl (Slab.isPotential_energy hv.measurable L m) (Limit.energy_nonneg _ _ _)
      (one_div_pos.mpr hT)
  have hp := Soft.canonical_pos hv.measurable hl hT m
  exact le_of_tendsto_of_tendsto' ((hg _).div (hg _) (hp _).ne')
    (((hg _).div (hg _) (hp _).ne').add_const _) (mesh hv hd hT hL hn m)

end Bulk.AddOne

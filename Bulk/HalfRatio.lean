module

public import Bulk.HalfWideTrace
public import Bulk.HalfGaussian
public import Bulk.Continuum
public import Bulk.LimitLower
public import Bulk.Theta
import Bulk.SlabLimit

/-! # A bound on the long-time projected trace using ordinary one-particle insertion -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Bulk.Half
open RareArms Chessboard LoopBounds

variable {v : Space → ℝ≥0∞} {d D L T η t : ℝ} {n : ℕ}

lemma insert_limit (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hd : 0 < d)
    (hn : ((n+1:ℕ):ℝ) ≤ 2*d*L^3) :
    (partitionFunction v L T n 0).re ≤ insertionCost v d T 2 * (partitionFunction v L T (n+1) 0).re := by
  have hr := (show (0:ℝ) < 2 by norm_num)
  have ht := LimitLower.tendsto_fieldTrace hv.measurable hL hT
  refine le_of_tendsto_of_tendsto' (ht n) ((ht _).const_mul _) fun m => ?_
  have hg (k : ℕ) : Tendsto (Slab.gridTrace L (1/T) (energy v L m (ι:=Fin k))) atTop
      (𝓝 (fieldTrace v L T m k 0)) := by
    rw [Insertion.fieldTrace_zero]
    exact Slab.tendsto_gridTrace hL (Slab.isPotential_energy hv.measurable L m)
      (Limit.energy_nonneg _ _ _) (one_div_pos.mpr hT)
  refine le_of_tendsto_of_tendsto' (hg n) ((hg _).const_mul _) fun j => ?_
  have h := ratio_one hv hd hL hT hr m j n hn
  have hp := Slab.gridTrace_energy_pos (n:=n+1) hv.measurable hL hT m j
  rwa [Soft.torusPart_eq hv.measurable hL hT,Soft.torusPart_eq hv.measurable hL hT,
    ← ENNReal.ofReal_mul (Bulk.cost_pos hd hT hr).le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Bulk.cost_pos hd hT hr).le hp.le)] at h

lemma return_price (hL : 0 < L) (hT : 0 < T) (hD : 0 < D) (hη : 0 < η)
    (h₁ : T ≤ D^2) (h₂ : 1 ≤ D*L) :
    pheat L ((1+η)*(1/T)) 0 ≤ ENNReal.ofReal (8*D^3) := by
  have hi : 1/T ≤ (1+η)*(1/T) := le_mul_of_one_le_left (by positivity) (by linarith)
  refine (price_trace hL (one_div_pos.mpr hT) hi).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [heatPrice,one_div_one_div]
  have ht : thermal T ≤ D^3 := by
    refine (Real.rpow_le_rpow hT.le h₁ (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hD.le]
    norm_num
  have hl : 1/L^3 ≤ D^3 := by
    rw [div_le_iff₀ (by positivity),← mul_pow]
    exact one_le_pow₀ h₂
  linarith

lemma price_comparison (hL : 0 < L) (hT : 0 < T) (hD : 0 < D) (hη : 0 < η)
    (h₁ : T ≤ D^2) (h₂ : 1 ≤ D*L) (hn : D^3*L^3/2 ≤ ((n+1:ℕ):ℝ)) :
    n + ENNReal.ofReal (L^3) * pheat L ((1+η)*(1/T)) 0 ≤ ((n+1:ℕ):ℝ≥0∞) * 17 := by
  refine (add_le_add le_rfl (mul_le_mul_right (return_price hL hT hD hη h₁ h₂) _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_natCast,
    show (17:ℝ≥0∞) = ENNReal.ofReal 17 by norm_num,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast at hn ⊢
  linarith

lemma wide_ratio (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hD : 0 < D) (hη : 0 < η)
    (h₁ : T ≤ D^2) (h₂ : 1 ≤ D*L) (hn : D^3*L^3/2 ≤ ((n+1:ℕ):ℝ))
    (hn' : ((n+1:ℕ):ℝ) ≤ 2*D^3*L^3) :
    tr (wide hv hL (one_div_pos.mpr hT) (1+η) n) ≤
      ENNReal.ofReal (17 * insertionCost v (D^3) T 2) * tr (heat hv hL (one_div_pos.mpr hT) (n+1)) := by
  have hZ : tr (heat hv hL (one_div_pos.mpr hT) n) ≤
      ENNReal.ofReal (insertionCost v (D^3) T 2) * tr (heat hv hL (one_div_pos.mpr hT) (n+1)) := by
    rw [heat_tr hv hL hT,heat_tr hv hL hT,← ENNReal.ofReal_mul (Bulk.cost_pos (by positivity) hT (by norm_num)).le]
    exact ENNReal.ofReal_le_ofReal (insert_limit hv hL hT (by positivity) hn')
  apply (ENNReal.mul_le_mul_iff_right (by simp : ((n+1:ℕ):ℝ≥0∞) ≠ 0) (ENNReal.natCast_ne_top _)).mp
  refine (wide_tr hv hL (one_div_pos.mpr hT) (show 0 < 1+η by positivity) n).trans
    ((mul_le_mul' (price_comparison hL hT hD hη h₁ h₂ hn) hZ).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 17)]
  norm_num only [ENNReal.ofReal_ofNat]
  simp only [mul_assoc]

end Bulk.Half

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.GridLaw
public import Bulk.GasLimitPartition
import Bulk.Continuum
import Bulk.SlabLimit

/-!
# Lower bounds pass from the time grid to the gas
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

open BoseGas2D.Gas

namespace Bulk


namespace LimitLower

open Limit
open scoped Nat Topology

/-! ### The sums on the time grid -/

section Grid

variable {v : Space → ℝ≥0∞} {L T : ℝ}

private theorem gridPart_eq (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j n : ℕ) :
    gridPart v L T m j n = ENNReal.ofReal (closedSum L n (fun _ => 1)
      (gridKernel (energy v L m) (1 / T / (j + 1)) j)) := by
  have := isFiniteMeasure_cellVol hL n
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have h := sum_tsum_lintegral (fun π => isFrame_closed hL n π)
    (isDominated_gridKernel hv L ht m j) hL ht isWeight_one fun _ => zero_le_one
  rw [closedSum, ← inv_factorial_mul_ofReal, ← h, ← lintegral_closed_eq hv hL (by positivity) m j n]
  unfold gridPart part
  simp_rw [links_tsum_eq, ENNReal.ofReal_one]

private theorem gridSecond_eq (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j n : ℕ) :
    gridSecond v L T m j n = ENNReal.ofReal (closedSum L n (fun u => (∑ i, (u i 0 : ℝ)) ^ 2)
      (gridKernel (energy v L m) (1 / T / (j + 1)) j)) := by
  have := isFiniteMeasure_cellVol hL n
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have h := sum_tsum_lintegral (fun π => isFrame_closed hL n π)
    (isDominated_gridKernel hv L ht m j) hL ht isWeight_sq fun _ => sq_nonneg _
  rw [closedSum, ← inv_factorial_mul_ofReal, ← h, ← lintegral_closed_eq hv hL (by positivity) m j n]
  rfl

private theorem gridOpen_eq (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j n : ℕ)
    (x y : Space) :
    gridOpen v L T m j n x y = ENNReal.ofReal (openSum L n x y
      (gridKernel (energy v L m) (1 / T / (j + 1)) j)) := by
  have := isFiniteMeasure_cellVol hL n
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have h := sum_tsum_lintegral (fun π => isFrame_open hL n x y π)
    (isDominated_gridKernel hv L ht m j) hL ht isWeight_one fun _ => zero_le_one
  simp only [ENNReal.ofReal_one] at h
  rw [openSum, ← inv_factorial_mul_ofReal, ← h, ← lintegral_open_eq hv hL (by positivity) m j n]
  rfl

end Grid

/-! ### The limit along the dyadic grids -/

/-- An inequality that holds for every truncation on all fine dyadic time grids passes to the kernel
of the gas, when it is continuous under dominated convergence of the kernels. -/
theorem nonneg_of_dyadic_from (m₀ : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Space → ℝ≥0∞}
    (hv : Measurable v) (L : ℝ) {t : ℝ} (ht : 0 < t) {F : ((ι → Space) → (ι → Space) → ℝ) → ℝ}
    (hF : ∀ (K : ℕ → (ι → Space) → (ι → Space) → ℝ) (K' : (ι → Space) → (ι → Space) → ℝ),
      (∀ k, IsDominated t (K k)) → (∀ X Y, Tendsto (fun k => K k X Y) atTop (𝓝 (K' X Y))) →
        Tendsto (fun k => F (K k)) atTop (𝓝 (F K')))
    (h : ∀ m : ℕ, m₀ ≤ m → ∃ p₀ : ℕ, ∀ p ≥ p₀,
      0 ≤ F (gridKernel (energy v L m) (t / ((2 ^ p - 1 : ℕ) + 1)) (2 ^ p - 1))) :
    0 ≤ F (planeKernel v L t) := by
  have hdyadic : Tendsto (fun p : ℕ => 2 ^ p - 1) atTop atTop :=
    tendsto_atTop_mono (fun p => Nat.le_sub_one_of_lt Nat.lt_two_pow_self) tendsto_id
  refine ge_of_tendsto' (hF _ _ (fun m => isDominated_boundedKernel hv L ht (m + m₀))
    fun X Y => (tendsto_boundedKernel hv L ht X Y).comp (tendsto_add_atTop_nat m₀)) fun m => ?_
  obtain ⟨p₀, hp₀⟩ := h (m + m₀) (Nat.le_add_left m₀ m)
  exact ge_of_tendsto (hF (fun p => gridKernel (energy v L (m + m₀))
    (t / ((2 ^ p - 1 : ℕ) + 1)) (2 ^ p - 1)) _ (fun p => isDominated_gridKernel hv L ht (m + m₀) _)
      fun X Y => (tendsto_gridKernel_energy hv L ht (m + m₀) X Y).comp hdyadic)
        (eventually_atTop.2 ⟨p₀, hp₀⟩)

theorem nonneg_of_dyadic {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Space → ℝ≥0∞}
    (hv : Measurable v) (L : ℝ) {t : ℝ} (ht : 0 < t) {F : ((ι → Space) → (ι → Space) → ℝ) → ℝ}
    (hF : ∀ (K : ℕ → (ι → Space) → (ι → Space) → ℝ) (K' : (ι → Space) → (ι → Space) → ℝ),
      (∀ k, IsDominated t (K k)) → (∀ X Y, Tendsto (fun k => K k X Y) atTop (𝓝 (K' X Y))) →
        Tendsto (fun k => F (K k)) atTop (𝓝 (F K')))
    (h : ∀ m : ℕ, 1 ≤ m → ∃ p₀ : ℕ, ∀ p ≥ p₀,
      0 ≤ F (gridKernel (energy v L m) (t / ((2 ^ p - 1 : ℕ) + 1)) (2 ^ p - 1))) :
    0 ≤ F (planeKernel v L t) :=
  nonneg_of_dyadic_from 1 hv L ht hF h

/-! ### Positivity of the partition function -/

/-- Without particles the potential does not matter. -/
theorem fieldTrace_empty (v : Space → ℝ≥0∞) (L T : ℝ) (m : ℕ) :
    fieldTrace v L T m 0 0 = fieldTrace v L T 0 0 0 := by
  unfold fieldTrace
  congr 1

/-- The partition functions for the truncated interactions converge to the one of the gas. -/
theorem tendsto_fieldTrace {v : Space → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (n : ℕ) : Tendsto (fun m => fieldTrace v L T m n 0) atTop
      (𝓝 (partitionFunction v L T n 0).re) := by
  have ht : 0 < 1 / T := one_div_pos.2 hT
  rw [partitionFunction_zero hv hL hT, Complex.ofReal_re]
  refine (tendsto_closedSum hL ht isWeight_one (fun m => isDominated_boundedKernel hv L ht m)
    (tendsto_boundedKernel hv L ht)).congr fun m => ?_
  rw [Insertion.fieldTrace_zero, Slab.boseTrace_eq hL ht (isDominated_boundedKernel hv L ht m)]

end LimitLower

open LimitLower Limit

/-- Exact stability of the partition function once the cutoff reaches one. -/
theorem Soft.partition_eq [Profile] {ρ L T : ℝ} (hside : 2 < L) (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    (partitionFunction (softCore ρ) L T n 0).re = fieldTrace (softCore ρ) L T 1 n 0 := by
  apply tendsto_nhds_unique (tendsto_fieldTrace (measurable_core ρ) hL hT n)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  rw [Insertion.fieldTrace_zero, Insertion.fieldTrace_zero, energy_stable hside hρ hm]

/-- Positivity for L > 2 and every positive temperature. -/
theorem Soft.partition_pos [Profile] {ρ L T : ℝ} (hside : 2 < L) (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    0 < (partitionFunction (softCore ρ) L T n 0).re := by
  rw [partition_eq hside hρ hL hT]
  exact canonical_pos (measurable_core ρ) hL hT _ _

theorem le_superfluidFraction_of_grid_from (m₀ : ℕ) {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (hpos : 0 < (partitionFunction v L T n 0).re)
    (h : ∀ m : ℕ, m₀ ≤ m → ∃ p₀ : ℕ, ∀ p ≥ p₀,
      ENNReal.ofReal c * gridPart v L T m (2 ^ p - 1) n ≤ gridSecond v L T m (2 ^ p - 1) n) :
    L ^ 2 * T / (2 * n) * c ≤ superfluidFraction v L T n := by
  have hvm := hv.measurable
  have ht : 0 < 1 / T := one_div_pos.2 hT
  rw [partitionFunction_zero hvm hL hT, Complex.ofReal_re] at hpos
  have hle : c * closedSum L n (fun _ => 1) (planeKernel v L (1 / T)) ≤
      closedSum L n (fun u => (∑ i, (u i 0 : ℝ)) ^ 2) (planeKernel v L (1 / T)) := by
    refine sub_nonneg.1 (nonneg_of_dyadic_from m₀ hvm L ht (F := fun K =>
      closedSum L n (fun u => (∑ i, (u i 0 : ℝ)) ^ 2) K - c * closedSum L n (fun _ => 1) K)
      (fun K K' hK hlim => (tendsto_closedSum hL ht isWeight_sq hK hlim).sub
        ((tendsto_closedSum hL ht isWeight_one hK hlim).const_mul c)) fun m hm => ?_)
    obtain ⟨p₀, hp₀⟩ := h m hm
    refine ⟨p₀, fun p hp => sub_nonneg.2 ?_⟩
    have h1 := hp₀ p hp
    rw [gridPart_eq hvm hL hT, gridSecond_eq hvm hL hT, ← ENNReal.ofReal_mul hc] at h1
    exact (ENNReal.ofReal_le_ofReal_iff
      (closedSum_nonneg (isDominated_gridKernel hvm L ht m _) fun _ => sq_nonneg _)).1 h1
  rw [superfluidFraction_eq hvm hL hT n hpos]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hpos).2 hle) (by positivity)

theorem le_densityMatrix_of_grid_from (m₀ : ℕ) {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (n : ℕ) (x y : Space) {c : ℝ} (hc : 0 ≤ c)
    (hpos : 0 < (partitionFunction v L T (n + 1) 0).re)
    (h : ∀ m : ℕ, m₀ ≤ m → ∃ p₀ : ℕ, ∀ p ≥ p₀,
      ENNReal.ofReal c * gridPart v L T m (2 ^ p - 1) (n + 1) ≤ gridOpen v L T m (2 ^ p - 1) n x y) :
    (densityMatrix v L T n x y).im = 0 ∧ c ≤ (densityMatrix v L T n x y).re := by
  have hvm := hv.measurable
  have ht : 0 < 1 / T := one_div_pos.2 hT
  rw [partitionFunction_zero hvm hL hT, Complex.ofReal_re] at hpos
  have hle : c * closedSum L (n + 1) (fun _ => 1) (planeKernel v L (1 / T)) ≤
      openSum L n x y (planeKernel v L (1 / T)) := by
    refine sub_nonneg.1 (nonneg_of_dyadic_from m₀ hvm L ht
      (F := fun K => openSum L n x y K - c * closedSum L (n + 1) (fun _ => 1) K)
      (fun K K' hK hlim => (tendsto_openSum hL ht x y hK hlim).sub
        ((tendsto_closedSum hL ht isWeight_one hK hlim).const_mul c)) fun m hm => ?_)
    obtain ⟨p₀, hp₀⟩ := h m hm
    refine ⟨p₀, fun p hp => sub_nonneg.2 ?_⟩
    have h1 := hp₀ p hp
    rw [gridPart_eq hvm hL hT, gridOpen_eq hvm hL hT, ← ENNReal.ofReal_mul hc] at h1
    exact (ENNReal.ofReal_le_ofReal_iff
      (openSum_nonneg (isDominated_gridKernel hvm L ht m _))).1 h1
  rw [densityMatrix_eq hvm hL hT, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, (le_div_iff₀ hpos).2 hle⟩

theorem le_superfluidFraction_of_grid {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (hpos : 0 < (partitionFunction v L T n 0).re)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ p₀ : ℕ, ∀ p ≥ p₀,
      ENNReal.ofReal c * gridPart v L T m (2 ^ p - 1) n ≤ gridSecond v L T m (2 ^ p - 1) n) :
    L ^ 2 * T / (2 * n) * c ≤ superfluidFraction v L T n :=
  le_superfluidFraction_of_grid_from 1 hv hL hT n hc hpos h

theorem le_densityMatrix_of_grid {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (n : ℕ) (x y : Space) {c : ℝ} (hc : 0 ≤ c)
    (hpos : 0 < (partitionFunction v L T (n + 1) 0).re)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ p₀ : ℕ, ∀ p ≥ p₀,
      ENNReal.ofReal c * gridPart v L T m (2 ^ p - 1) (n + 1) ≤ gridOpen v L T m (2 ^ p - 1) n x y) :
    (densityMatrix v L T n x y).im = 0 ∧ c ≤ (densityMatrix v L T n x y).re :=
  le_densityMatrix_of_grid_from 1 hv hL hT n x y hc hpos h

/-- An upper bound for the one-particle density matrix passes to the limit along the dyadic grids. -/
theorem densityMatrix_le_of_dyadic {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (n : ℕ) (x y : Space) {B : ℝ} (hB : 0 ≤ B)
    (hpos : 0 < (partitionFunction v L T (n + 1) 0).re)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ p₀ : ℕ, ∀ p ≥ p₀,
      gridOpen v L T m (2 ^ p - 1) n x y ≤ ENNReal.ofReal B * gridPart v L T m (2 ^ p - 1) (n + 1)) :
    (densityMatrix v L T n x y).im = 0 ∧ 0 ≤ (densityMatrix v L T n x y).re ∧
      (densityMatrix v L T n x y).re ≤ B := by
  have hvm := hv.measurable
  have ht : 0 < 1 / T := one_div_pos.2 hT
  rw [partitionFunction_zero hvm hL hT, Complex.ofReal_re] at hpos
  have hle : openSum L n x y (planeKernel v L (1 / T)) ≤
      B * closedSum L (n + 1) (fun _ => 1) (planeKernel v L (1 / T)) := by
    refine sub_nonneg.1 (nonneg_of_dyadic hvm L ht
      (F := fun K => B * closedSum L (n + 1) (fun _ => 1) K - openSum L n x y K)
      (fun K K' hK hlim => ((tendsto_closedSum hL ht isWeight_one hK hlim).const_mul B).sub
        (tendsto_openSum hL ht x y hK hlim)) fun m hm => ?_)
    obtain ⟨p₀, hp₀⟩ := h m hm
    refine ⟨p₀, fun p hp => sub_nonneg.2 ?_⟩
    have h1 := hp₀ p hp
    rw [gridPart_eq hvm hL hT, gridOpen_eq hvm hL hT, ← ENNReal.ofReal_mul hB] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB
      (closedSum_nonneg (isDominated_gridKernel hvm L ht m _) fun _ => zero_le_one))).1 h1
  rw [densityMatrix_eq hvm hL hT, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, div_nonneg (openSum_nonneg (isDominated_planeKernel hvm L ht)) hpos.le,
    (div_le_iff₀ hpos).2 hle⟩

end Bulk

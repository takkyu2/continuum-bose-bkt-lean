module

public import Bulk.LocalRequirement
public import Bulk.Order
public import Bulk.Stiffness
public import Bulk.Maximal

/-! # Simultaneous positive stiffness and a macroscopic occupation -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Bulk
open Kernel

theorem mode_lower {v : Space → ℝ≥0∞} (hv : IsRepulsive v)
    {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (n : ℕ) (b : ℝ)
    (h : ∀ y, b ≤ (densityMatrix v L T n 0 y).re) :
    L^3 * b ≤ spatialMoment v L T n 0 := by
  rw [moment_zero]
  have hvol : volume (cell L) ≠ ⊤ := by rw [Unfold.volume_cell hL]; exact ENNReal.ofReal_ne_top
  have hm := integral_mono (integrableOn_const (C := b) hvol) (int_row hv hL hT n 0) h
  rwa [setIntegral_const,Measure.real,Unfold.volume_cell hL,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at hm

theorem mode_upper {v : Space → ℝ≥0∞} (hv : IsRepulsive v)
    {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    spatialMoment v L T n 0 ≤ (n+1:ℝ) := by
  rw [moment_zero]
  have hvol : volume (cell L) ≠ ⊤ := by rw [Unfold.volume_cell hL]; exact ENNReal.ofReal_ne_top
  have hm := integral_mono (int_row hv hL hT n 0)
    (integrableOn_const (C := (n+1:ℝ)/L^3) hvol) fun y => (density_bounds hv hL hT n 0 y).2.2
  rw [setIntegral_const,Measure.real,Unfold.volume_cell hL,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_div_cancel₀ _ (by positivity)] at hm
  exact hm

theorem Soft.condensed [Profile] (Θ : ℝ) (hnr : Local.near Profile.shape Θ) :
    ∃ ρ₀ a d : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < d ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
        0 < (partitionFunction (softCore ρ) L T (n+1) 0).re ∧
        a ≤ superfluidFraction (softCore ρ) L T (n+1) ∧
        (∀ x y, (densityMatrix (softCore ρ) L T n x y).im = 0 ∧
          d * ρ ≤ (densityMatrix (softCore ρ) L T n x y).re ∧
          (densityMatrix (softCore ρ) L T n x y).re ≤ (n+1:ℝ)/L^3) ∧
        d/2 * (n+1:ℝ) ≤ spatialMoment (softCore ρ) L T n 0 ∧
        spatialMoment (softCore ρ) L T n 0 ≤ (n+1:ℝ) := by
  obtain ⟨ρ₁,a,h₁,ha,H⟩ := Soft.stiffness Θ hnr
  obtain ⟨ρ₂,d,h₂,hd,K⟩ := Soft.offDiagonal Θ hnr
  refine ⟨max ρ₁ ρ₂,a,d,le_max_of_le_left h₁,ha,hd,fun ρ hρ T ht => ?_⟩
  obtain ⟨hρ₁,hρ₂⟩ := max_le_iff.mp hρ
  have hv := Soft.repulsive (one_pos.trans_le (h₁.trans hρ₁))
  obtain ⟨L₁,hL₁,h⟩ := H ρ hρ₁ T ht
  obtain ⟨L₂,hL₂,h'⟩ := K ρ hρ₂ T ht
  refine ⟨max L₁ L₂,lt_max_of_lt_left hL₁,fun n L hL hn hn' => ?_⟩
  obtain ⟨hL1,hL2⟩ := max_le_iff.mp hL
  have hL0 : 0 < L := by linarith
  obtain ⟨hpos,hs⟩ := h n L hL1 hn hn'
  have hγ := h' n L hL2 hn hn'
  refine ⟨hpos,hs,fun x y => ⟨(hγ x y).1,(hγ x y).2,
    (density_bounds hv hL0 ht.1 n x y).2.2⟩,?_,mode_upper hv hL0 ht.1 n⟩
  refine le_trans ?_ (mode_lower hv hL0 ht.1 n _ (fun y => (hγ 0 y).2))
  linarith [mul_le_mul_of_nonneg_left hn' hd.le]

/-- Measurable even profiles with the origin in their essential support. All constants are chosen before L. -/
theorem high_density (w : Space → ℝ≥0∞) (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (hb : ∀ x, w x ≤ 1) (hc : ∀ r : ℝ, 0 < r → 0 < volume {x : Space | ‖x‖ < r ∧ 0 < w x})
    (hr : ∀ x, 1 < ‖x‖ → w x = 0)
    (Θ : ℝ) :
    ∃ ρ₀ a d : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < d ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := fun x => ENNReal.ofReal (1/ρ) * w x
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
        0 < (partitionFunction v L T (n+1) 0).re ∧ a ≤ superfluidFraction v L T (n+1) ∧
        (∀ x y, (densityMatrix v L T n x y).im = 0 ∧ d * ρ ≤ (densityMatrix v L T n x y).re ∧
          (densityMatrix v L T n x y).re ≤ (n+1:ℝ)/L^3) ∧
        d/2 * (n+1:ℝ) ≤ spatialMoment v L T n 0 ∧ spatialMoment v L T n 0 ≤ (n+1:ℝ) := by
  letI : Profile := ⟨w,hw,he,hb,hr⟩
  exact Soft.condensed Θ (Local.at_origin hc Θ)

end Bulk

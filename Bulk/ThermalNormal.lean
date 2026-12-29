module

public import Bulk.ThermalBounds

/-! # A uniform normal region above the ideal temperature -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Normal

open MeasureTheory Filter Topology
open BoseGas2D.Gas BoseGas2D.Gas.Disk
open scoped ENNReal



theorem above_ideal {ε : ℝ} (hε : 0 < ε) :
    ∃ δ C c B b : ℝ, ∃ D : ℕ → ℝ,
      0 < δ ∧ 0 < C ∧ 0 < c ∧ 0 < B ∧ 0 < b ∧ (∀ k, 0 < D k) ∧
      ∀ v : Space → ℝ≥0∞, IsRepulsive v →
      ∀ ρ T, 0 < ρ → ρ * strength v ^ 3 ≤ δ → (1+ε)*idealTemperature ρ ≤ T →
      ∀ (n : ℕ) (L : ℝ), 1 ≤ Real.sqrt T * L →
        ((n+1:ℕ):ℝ) ≤ (1+ε)*ρ*L^3 → normalBounds v L T n C c B b D := by
  have hR : 0 < 1+ε := by positivity
  have hr : 0 < critical / Real.sqrt (1+ε) := div_pos critical_pos (by positivity)
  have hs : 1 < Real.sqrt (1+ε) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  obtain ⟨δ,C,c,B,b,hδ,hC,hc,hB,hb,hh⟩ := finite hr (div_lt_self critical_pos hs)
  refine ⟨δ/(1+ε),3*C,c,B,b,radialBound C c,by positivity,by positivity,hc,hB,hb,
    fun k => lt_max_of_lt_left one_pos,fun v hv ρ T hρ hd hT n L hL hn => ?_⟩
  have ht := (mul_pos hR (ideal_pos hρ)).trans_le hT
  have hl : 0 < L := pos_of_mul_pos_right (one_pos.trans_le hL) (Real.sqrt_nonneg _)
  have hsize : size n L ≤ (1+ε)*ρ := (div_le_iff₀ (by positivity : 0 < L^3)).mpr hn
  have hu := (div_le_iff₀ (thermal_pos ht)).mpr (hsize.trans (below_capacity hε hρ hT))
  have hv' : size n L * strength v ^ 3 ≤ δ := by
    refine (mul_le_mul_of_nonneg_right hsize (pow_nonneg (strength_nn v) _)).trans ?_
    rw [mul_assoc]
    exact (le_div_iff₀' hR).mp hd
  obtain ⟨hw,hm,hg⟩ := hh v hv n L T hl ht hL hu hv'
  exact together hv hl ht hC hc hb hw hm hg

end Bulk.Normal

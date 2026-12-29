module

public import Bulk.DenseCore

/-! # Choosing the interaction scale independently of the height and density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

lemma level (hw : 0 < ω) (hu : 0 < u) (hH : 0 < H) (hρ : 0 < ρ)
    (hb : 1/ρ < small H) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ H*ρ*t^3 = 1458 ∧
      ∀ (L : ℝ) (m : ℕ) (v : Space → ℝ≥0∞), 0 < L → KernelTest v ρ ω m →
        Spread.Strength v L m t (scaleCost ω u * H * u) := by
  obtain ⟨t,ht,ht',_,he⟩ := spacing (r:=1/ρ) (by positivity)
    (by
      have hm : 1 ≤ ρ := by
        obtain ⟨h1,h2⟩ := lt_min_iff.mp hb
        rw [div_lt_div_iff₀ hρ (by norm_num)] at h1
        rw [div_lt_div_iff₀ hρ hH] at h2
        by_contra! hh
        nlinarith
      field_simp
      exact hm) hρ hH hb
  refine ⟨t,ht,ht',he,fun L m v hL hv => ?_⟩
  obtain ⟨φ,A,r,ha,hm,hr,hc,hR,g,hφ⟩ := hv.window
  have ht₀ : r ≤ t := by
    obtain ⟨s,hs,_,h₁,h₂⟩ := spacing hr hR hρ hH hb
    have he' := mul_left_cancel₀ (by positivity : H*ρ ≠ 0) (h₂.trans he.symm)
    exact h₁.trans (le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) ht.le he'.le)
  refine Spread.lower hv.rep.measurable hv.rep.even g hφ hL hm ha hr hc ht₀ (by positivity) ?_
  have hy := Spread.vol_pos one_pos
  have hx := (le_div_iff₀ (by positivity : 0 < 8192 * Spread.vol 1 * u * 1458)).mp
    (min_le_right (1:ℝ) (ω / (8192 * Spread.vol 1 * u * 1458)))
  rw [le_div_iff₀ hρ]
  unfold scaleCost
  convert hx using 1
  conv_rhs => arg 2; rw [← he]
  ring

end Bulk.Dense

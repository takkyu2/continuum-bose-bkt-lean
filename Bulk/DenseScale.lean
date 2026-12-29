module

public import Bulk.DenseCharge

/-! # Arbitrary field strengths via an inverse-volume spacing -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

variable [ThermalWindow]

theorem exists_scale (hw : 0 < ω) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ H, 0 < H →
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ, 0 < ρ → 1 / ρ < ε → ∀ (L : ℝ) (k : ℕ) [NeZero k],
      0 < L → energyUnit ≤ (L / k) ^ 2 * energyScale ρ → ∃ s : ℕ, 0 < s ∧
        (s : ℝ) ^ 2 ≤ 4 * H * ρ * (L / k) ^ 3 ∧
          ∀ (m : ℕ) (v : Space → ℝ≥0∞), KernelTest v ρ ω m → ∀ n, BoxCost v L m k s (c * H * energyScale ρ) n := by
  have hu := energyUnit_pos
  have hc := cost_pos hw hu
  refine ⟨_,hc,min_le_left _ _,fun H hH => ⟨_,small_pos hH, fun ρ hρ hb L k _ hL hs => ?_⟩⟩
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hs' : 1 ≤ L/k := by nlinarith [div_pos hL hk, side_one hs]
  obtain ⟨t,ht,ht',he,hl⟩ := level hw hu hH hρ hb
  obtain ⟨s,hs₀,hc',hp⟩ := cells_cap hs' he ht ht'
  exact ⟨s,hs₀,hc',fun m v hv => (hl L m v hL hv).box hL
    (by positivity) ht ht' hs' hp⟩

end Bulk.Dense

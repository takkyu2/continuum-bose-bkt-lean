-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the high-density unit disk project on Lean 4.36.0.
module

public import BoseGas2D.Gas.LowDefs
import BoseGas2D.Gas.HighTemperature
import BoseGas2D.Gas.LowTemperature

/-!
# The two phases of the high-density planar disk gas

The two phases and the endpoints `T_-(ρ)` and `T_+(ρ)`.
-/

@[expose] public section

open Filter Topology

namespace BoseGas2D.Gas

/-- The two sets of estimates exclude each other: along the samples with `n + 1 = ρ L²` the superfluid
fraction would stay above a positive number and tend to zero. -/
theorem Transition.not_both {v : ℝ → ENNReal} {ρ T : ℝ} (hρ : 0 < ρ) (hs : IsSuperfluidPhase v ρ T)
    (hn : IsNormalPhase v ρ T) : False := by
  obtain ⟨a, _, _, _, _, δ, L₀, ha, _, _, _, _, hδ, _, H⟩ := hs
  obtain ⟨C, c, δ', L₀', _, hc, hδ', _, H'⟩ := hn
  have hL : Tendsto (fun n : ℕ => √(((n + 1 : ℕ) : ℝ) / ρ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat 1)).atTop_div_const hρ)
  have hdecay : Tendsto (fun L : ℝ => C * Real.exp (-c * L)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc))).const_mul C
    simpa using this
  obtain ⟨n, h1, h2, h3⟩ := ((hL.eventually_ge_atTop L₀).and ((hL.eventually_ge_atTop L₀').and
    ((hdecay.comp hL).eventually_lt_const ha))).exists
  have hsq : ((n + 1 : ℕ) : ℝ) / √(((n + 1 : ℕ) : ℝ) / ρ) ^ 2 = ρ := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hzero : |((n + 1 : ℕ) : ℝ) / √(((n + 1 : ℕ) : ℝ) / ρ) ^ 2 - ρ| = 0 := by
    rw [hsq, sub_self, abs_zero]
  exact absurd ((H n _ h1 (hzero.trans_le hδ.le)).2.1.trans (H' n _ h2 (hzero.trans_le hδ'.le)).2.2.1)
    (not_le.2 h3)

/-- `T_- ≤ T_+` at every positive density. -/
theorem Transition.lowerEndpoint_le_upperEndpoint {v : ℝ → ENNReal} {ρ : ℝ} (hρ : 0 < ρ) :
    lowerEndpoint v ρ ≤ upperEndpoint v ρ := by
  refine sSup_le fun t ht => le_sInf fun t' ht' => ?_
  obtain ⟨s, rfl, hs, H⟩ := ht
  obtain ⟨s', rfl, hs', H'⟩ := ht'
  refine EReal.coe_le_coe_iff.2 (not_lt.1 fun hlt => ?_)
  exact Transition.not_both hρ (H ((s + s') / 2) (by linarith) (by linarith)) (H' ((s + s') / 2) (by linarith))

/-- A genuine transition for one and the same continuum gas at fixed density. -/
theorem Disk.transition {Θ : ℝ} (hΘ : 0 < Θ) :
    ∃ ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ ρ ≥ ρ₀,
      (∀ T, 0 < T → T ≤ Θ → IsSuperfluidPhase (disk ρ) ρ T) ∧
      (∀ T, 64 * Real.pi * ρ ≤ T → IsNormalPhase (disk ρ) ρ T) ∧
      (Θ : EReal) ≤ lowerEndpoint (disk ρ) ρ ∧
      lowerEndpoint (disk ρ) ρ ≤ upperEndpoint (disk ρ) ρ ∧
      upperEndpoint (disk ρ) ρ ≤ ((64 * Real.pi * ρ : ℝ) : EReal) := by
  obtain ⟨ρ₀, h₀, H⟩ := low_temperature Θ
  refine ⟨ρ₀, h₀, fun ρ hρ' => ?_⟩
  have h1 : 1 ≤ ρ := h₀.trans hρ'
  have hρ : 0 < ρ := one_pos.trans_le h1
  have hlow : ∀ T, 0 < T → T ≤ Θ → IsSuperfluidPhase (disk ρ) ρ T := by
    intro T hT ht
    exact H ρ hρ' T ⟨hT, ht⟩
  have hhigh (T : ℝ) (hT : 64 * Real.pi * ρ ≤ T) := high_temperature h1 hT
  refine ⟨hlow, hhigh, le_sSup ?_, Transition.lowerEndpoint_le_upperEndpoint hρ,
    sInf_le ?_⟩
  · exact ⟨_, rfl, by positivity, fun _ ht ha => hlow _ ht ha.le⟩
  · exact ⟨_, rfl, by positivity, fun _ ht => hhigh _ ht.le⟩

end BoseGas2D.Gas

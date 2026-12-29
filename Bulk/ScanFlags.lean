-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.ScanEnvironment
public import Bulk.SurviveDefs
import Bulk.Environment
import Bulk.EnvironmentScale
import Bulk.Continuum
import Bulk.FlagProbabilitySum

/-!
# Flags are rare
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.Scan

variable [ThermalWindow] [Regime]

open Bulk.Cubic (Vertex)

/-- **Flags are rare.** The mean of the bound for the flags in the law of the paths. The marks have the
probability `J/μ`, `μ = ρ s³`. -/
theorem flags (X R : ℝ) (hX : 0 ≤ X) {ν : ℝ} (hν : 0 < ν) :
    ∃ K B H ρ₁ A a κ₀ : ℝ, 256 * energyUnit ≤ K ∧ 8 * K ≤ B ∧ R * K ≤ B ∧ 0 < H ∧ 0 < ρ₁ ∧ 0 < A ∧ 0 < a ∧
      0 < κ₀ ∧ ∀ (M₁ : ℕ) (q : ℝ), 3 * Real.exp (-(X * (8*M₁+1))) ≤ q/4 → ∃ (J : ℝ) (K₁ : ℕ), 1 ≤ J ∧
        J ≤ H * (8 * M₁ + 1) ∧ (K₁ : ℝ) + 1 ≤ H * (8 * M₁ + 1) ∧
      ∀ ρ T, 0 < ρ → 1 / ρ < ρ₁ → J ≤ ρ → IsLow ρ T → A * Real.exp (-(a*ρ)) ≤ q/4 → ∀ (L : ℝ) (m n k q₀ : ℕ) [NeZero k],
        boxLength K ≤ L → ∀ gas : Matter ρ m, ρ * L ^ 3 / 2 ≤ n → (n : ℝ) ≤ 2 * ρ * L ^ 3 →
        IsScale ρ L K B k (1 / T / 2 ^ q₀) → J ≤ ρ * (L / k) ^ 3 ∧
          ∃ p₀ : ℕ, ∀ p ≥ p₀, q₀ ≤ p → ∀ (j' : ℕ), j' + 1 = 2 ^ (p - q₀) →
            ∀ (hj : 2 * (j' + 1) ≤ 2 ^ p - 1) (r₀ : ℝ), 0 < r₀ → r₀ ≤ 1 → ρ*r₀^3 ≤ κ₀ →
            ∀ (V : Finset (Vertex k)),
              gridMean gas.core L T m (fun w : Legs n (2 ^ p - 1) =>
                flagBound gas.core k (L / k) (1 / T / 2 ^ p) r₀ ν (J / (ρ * (L / k) ^ 3)) (q / 4) m K₁ M₁ V
                  (fun i => firstArm hj (w i)) (fun i => secondArm hj (w i))
                  fun i => secondAnchor hj (w i)) ≤
                ENNReal.ofReal (q ^ V.card) := by
  obtain ⟨c₁, C₂, K, B, ρ₁,A,a,κ₀, hc₁, -, hK, hB, hBR, hρ₁,hA,ha,hκ₀,hE⟩ :=
    environment R (lt_min hν (by norm_num : (0:ℝ)<1/2)) ((min_le_right _ _).trans (by norm_num))
  obtain ⟨H, hH, hM⟩ := exists_mark_bound c₁ C₂ X hc₁ hX (121 ^ 3)
  refine ⟨K,B,H,ρ₁,A,a,κ₀,hK,hB,hBR,hH,hρ₁,hA,ha,hκ₀, fun M₁ q hm => ?_⟩
  have hq4 : 0 < q / 4 := lt_of_lt_of_le (by positivity) hm
  obtain ⟨J, K₁, hJ, hJH, hKH, hM⟩ := hM (8 * M₁ + 1) (by omega) (q/4) (by push_cast; exact hm)
  have hJ0 : 0 < J := one_pos.trans_le hJ
  push_cast at hJH hKH
  refine ⟨J, K₁, hJ, hJH, hKH, ?_⟩
  intro ρ T hρ hρ' hJρ hT hqp
  have hE := hE ρ T hρ hρ' hT (q/4) hqp
  intro L m n k q₀ _ hL gas hn hn' hs
  have hμ : J ≤ ρ * (L / k) ^ 3 :=
    hJρ.trans (by
      have h := Environment.mean_lower ((boxLength_pos K).trans_le hL) hρ hK hs
      linarith only [h, hρ])
  obtain ⟨p₀, hE⟩ := hE L m n k q₀ hL gas hn hn' hs
  refine ⟨hμ, p₀, fun p hp hqp j' hj' hj r₀ hr₀ hr hκ V => ?_⟩
  have hv := gas.rep hρ
  have hE := hE p hp hqp j' hj' hj r₀ hr₀ hr hκ
  refine (FlagProbability.gridMean_flagBound_le hv.measurable hj hM ((boxLength_pos K).trans_le hL)
    (min_le_left _ _) ((min_le_right _ _).trans_lt (by norm_num)) hJ0 hμ hq4.le hq4.le hq4.le
    hE V).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  linarith

end Bulk.Scan

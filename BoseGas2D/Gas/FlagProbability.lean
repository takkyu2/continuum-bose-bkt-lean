-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the high-density unit disk project on Lean 4.36.0.
module

public import BoseGas2D.Gas.SurviveDefs
public import BoseGas2D.Gas.Environment
import BoseGas2D.Gas.EnvironmentScale
import Gas.Continuum
import BoseGas2D.Gas.FlagProbabilitySum

/-!
# Flags are rare
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

variable [ThermalWindow]

open Planar (Vertex)

namespace FlagProbability

/-- At high density a box contains many particles. -/
theorem le_mean_count {ρ L K B δ J : ℝ} {k : ℕ} (hρ : 0 < ρ) (hJ : 1 ≤ J) (hρJ : 1 / ρ < Real.exp (-J))
    (hK : 256 * energyUnit ≤ K) (hs : IsScale ρ L K B k δ) : J ≤ ρ * (L / k) ^ 2 := by
  exact (Disk.scale_large hρ hρJ).le.trans (Environment.mean_lower hρ hK hs)

end FlagProbability

/-- **Flags are rare.** The mean of the bound for the flags in the law of the paths. The marks have the
probability `J/μ`, `μ = ρ s²`. -/
theorem exists_flag_probability (X R : ℝ) (hX : 0 ≤ X) :
    ∃ K B H ρ₁ A a : ℝ, 256 * energyUnit ≤ K ∧ 8 * K ≤ B ∧ R * K ≤ B ∧ 0 < H ∧ 0 < ρ₁ ∧ 0 < A ∧ 0 < a ∧
      ∀ ν, 0 < ν → ∀ (M₁ : ℕ) (q : ℝ), 3 * Real.exp (-(X * (4*M₁+1))) ≤ q/4 → ∃ (J : ℝ) (K₁ : ℕ), 1 ≤ J ∧
        J ≤ H * (4 * M₁ + 1) ∧ (K₁ : ℝ) + 1 ≤ H * (4 * M₁ + 1) ∧
      ∀ ρ T, 0 < ρ → 1 / ρ < ρ₁ → J ≤ ρ → IsLow ρ T → A * Real.exp (-(a*ρ)) ≤ q/4 →
        ∀ (L : ℝ) (m n k q₀ : ℕ) [NeZero k],
        Disk.boxLength K ≤ L → 1 ≤ m → ρ * L ^ 2 / 2 ≤ n → (n : ℝ) ≤ 2 * ρ * L ^ 2 →
        IsScale ρ L K B k (1 / T / 2 ^ q₀) → J ≤ ρ * (L / k) ^ 2 ∧
          ∃ p₀ : ℕ, ∀ p ≥ p₀, q₀ ≤ p → ∀ (j' : ℕ), j' + 1 = 2 ^ (p - q₀) →
            ∀ (hj : 2 * (j' + 1) ≤ 2 ^ p - 1) (R : ℝ), 0 < R → ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ R ∧
            ∀ (V : Finset (Vertex k)),
              gridMean (disk ρ) L T m (fun w : Legs n (2 ^ p - 1) =>
                flagBound (disk ρ) k (L / k) (1 / T / 2 ^ p) r₀ ν (J / (ρ * (L / k) ^ 2)) (q / 4) m K₁ M₁ V
                  (fun i => firstArm hj (w i)) (fun i => secondArm hj (w i))
                  fun i => secondAnchor hj (w i)) ≤
                ENNReal.ofReal (q ^ V.card) := by
  obtain ⟨c₁, C₂, K, B, ρ₁,A,a, hc₁, -, hK, hB, hBR, hρ₁,hA,ha,hE⟩ :=
    exists_environment R
  obtain ⟨H, hH, hM⟩ := exists_mark_bound c₁ C₂ X hc₁ hX (121 ^ 2)
  refine ⟨K,B,H,ρ₁,A,a,hK,hB,hBR,hH,hρ₁,hA,ha, fun ν hν M₁ q hm => ?_⟩
  have hq4 : 0 < q / 4 := lt_of_lt_of_le (by positivity) hm
  obtain ⟨J, K₁, hJ, hJH, hKH, hM⟩ := hM (4 * M₁ + 1) (by omega) (q/4) (by push_cast; exact hm)
  have hJ0 : 0 < J := one_pos.trans_le hJ
  push_cast at hJH hKH
  refine ⟨J, K₁, hJ, hJH, hKH, ?_⟩
  intro ρ T hρ hρ' hJρ hT hqp
  let v := disk ρ
  have hv : IsRepulsive v := Disk.repulsive hρ
  have hE := hE (min ν (1 / 2)) (lt_min hν (by norm_num)) ρ T hρ hρ' hT (q/4) hqp
  intro L m n k q₀ _ hL hm hn hn' hs
  have hμ : J ≤ ρ * (L / k) ^ 2 :=
    hJρ.trans (le_mul_of_one_le_right hρ.le (by linarith [side_large (hK.trans hs.side_lower)]))
  obtain ⟨p₀, hE⟩ := hE L m n k q₀ hL hm hn hn' hs
  refine ⟨hμ, p₀, fun p hp hqp j' hj' hj R hR => ?_⟩
  obtain ⟨r₀, hr₀, hr, hE⟩ := hE p hp hqp j' hj' hj R hR
  refine ⟨r₀, hr₀, hr, fun V => ?_⟩
  refine (FlagProbability.gridMean_flagBound_le hv.measurable hj hM ((Disk.boxLength_pos K).trans_le hL)
    (min_le_left _ _) ((min_le_right _ _).trans_lt (by norm_num)) hJ0 hμ hq4.le hq4.le hq4.le
    hE V).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  linarith

end BoseGas2D.Gas

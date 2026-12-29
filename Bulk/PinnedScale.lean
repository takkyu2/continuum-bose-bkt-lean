-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Dyadic cut selection adapted to a density-dependent number of exchangeable arms.
module

public import Bulk.LocalRequirement
public import Bulk.PinnedArms
public import Bulk.TurnGrow
public import Bulk.GridLowerScales
public import Bulk.FlagProbability

/-! # A common winding-event estimate at every sufficiently fine mesh -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned



open MeasureTheory Set Classical Turn Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}
open Cut Limit


def WinsAll (v : Space → ℝ≥0∞) (ρ T : ℝ) (b u : ℕ) (D : ℝ) :=
  ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ (L : ℝ) (m n : ℕ), L₁ ≤ L → 1 ≤ m →
    ρ * L ^ 3 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 3 →
      ∃ p₀ : ℕ, ∀ P ≥ p₀,
        ∀ E : Event, bound E L (gridKernel (ι := Fin (n+1)) (energy v L m)
          (1/T/(((2^P-1:ℕ):ℝ)+1)) (2^P-1)) (threshold b u D L) (4*u)

variable [Profile] [ThermalWindow] [Local.Access]

set_option maxHeartbeats 920000 in
theorem simultaneous_grid (hp : 0 < p) (hp' : p ≤ 1) (ht : Sieve.Fine b p) :
    ∃ D ξ A a : ℝ, 0 < D ∧ 0 < ξ ∧ 0 < A ∧ 0 < a ∧ ∀ u : ℕ, Calibrated b u →
      ∀ ρ T, 0 < ρ → (u:ℝ)/ρ < ξ → IsLow ρ T → A * Real.exp (-(a*ρ)) ≤ p/4 →
        WinsAll (softCore ρ) ρ T b u D := by
  let Y := |Real.log (p/12)|
  have hY : 0 ≤ Y := abs_nonneg _
  obtain ⟨K,B,H,ρa,A,a,hK,hB8,_,hH,hρa,hA,ha,hprob⟩ := exists_flag_probability Y 1 hY
  have hu1 := energyUnit_ge
  have hB : 1 ≤ B := by linarith
  have hl := lowerConst_pos hB
  obtain ⟨M,_,hM⟩ := trials_linear (by positivity : 0 < min (lowerConst B/8) 1)
    (min_le_right _ _) hp hp'
  let D := H * (8 * (M:ℝ) + 1)
  let Q := (min (p / 16 / 3) (1 / 2)) ^ 2
  have hD : 0 < D := by unfold D; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  have hK0 : 0 < K := by linarith
  have hB0 : 0 < B := by linarith
  refine ⟨K, min (min ρa (1 / D)) (Q / (2048 * K * 8 * D)), A,a,hK0,by positivity,hA,ha,
    fun u hc ρ T hρ hρ1 hT henv => ?_⟩
  let M₁ := M*u
  let v := softCore ρ
  have hv : IsRepulsive v := Soft.repulsive hρ
  have hmarks : 3 * Real.exp (-(Y*(8*M₁+1))) ≤ p/4 := by
    have hs : -(Y*(8*M₁+1)) ≤ Real.log (p/12) := by
      have h1 : -Real.log (p/12) ≤ Y := neg_le_abs _
      linarith only [h1,mul_nonneg hY (Nat.cast_nonneg M₁)]
    linarith [(Real.le_log_iff_exp_le (by positivity)).mp hs]
  obtain ⟨J,K₁,hJ,hJ',hK₁,hprob⟩ := hprob (1/4/2) (by norm_num) M₁ p hmarks
  let η := armTolerance K₁ (p/16)
  have hη : 0 < η := armTolerance_pos _ (by positivity)
  have hu' : 1 ≤ (u:ℝ) := by exact_mod_cast (show 1 ≤ u from hc.mpos)
  have hJ0 : 0 < J := by linarith
  have hD' : H * (8 * M₁ + 1) ≤ D * u := by
    unfold D M₁
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left hu' hH.le]
  have hJD := hJ'.trans hD'
  simp only [lt_min_iff] at hρ1
  obtain ⟨⟨h1',hJρ⟩,h2'⟩ := hρ1
  have h1 := (div_le_div_of_nonneg_right hu' hρ.le).trans_lt h1'
  rw [div_lt_div_iff₀ hρ hD] at hJρ
  have h2 : 1/ρ < η / (2048*K) := by
    rw [div_lt_div_iff₀ hρ (by positivity)] at h2'
    change 1/ρ < Q / (8 * (K₁ + 1 : ℝ)) / (2048*K)
    rw [← div_mul_eq_div_div,div_lt_div_iff₀ hρ (by positivity)]
    linarith only [h2',mul_le_mul_of_nonneg_left (hK₁.trans hD') hK0.le]
  have hu : 0 < energyScale ρ := energyUnit_pos
  obtain ⟨L₁,hL₁,hprob⟩ := hprob ρ T hρ h1 (by linarith) hT henv
  obtain ⟨L₂,hL₂,hcells⟩ := GridLower.exists_cells hu hK0 100
  refine ⟨max L₁ L₂, lt_max_of_lt_left hL₁,fun L m n hL hm hn1 hn2 => ?_⟩
  -- the cells
  obtain ⟨k, hk0, hk, hKs, hKs'⟩ := hcells L ((le_max_right _ _).trans hL)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have : NeZero k := ⟨hk.ne'⟩
  have hL0 : 0 < L := hL₁.trans_le ((le_max_left _ _).trans hL)
  obtain ⟨s, rfl⟩ : ∃ s, L = k * s := ⟨L / k, by field_simp⟩
  have hLk : (k : ℝ) * s / k = s := mul_div_cancel_left₀ _ hkR.ne'
  have hs0 : 0 < s := pos_of_mul_pos_right hL0 hkR.le
  rw [hLk] at hKs hKs'
  have hs1 : 1 ≤ s := by
    have h4 := hK.trans hKs
    have hl := side_large h4
    nlinarith
  -- the time grid
  obtain ⟨q₀, hq₀, hlow, hup⟩ := GridLower.exists_dyadic (by positivity : 0 < s ^ 2 / B)
    (GridLower.time_bound hK hB8 hT hKs')
  have hscale : IsScale ρ (k * s) K B k (1 / T / 2 ^ q₀) := by
    refine ⟨hk, ?_, ?_, ?_, ?_⟩ <;> rw [hLk]
    · exact hKs
    · exact hKs'
    · exact hlow
    · rwa [mul_div_assoc]
  obtain ⟨hJμ, p₁, hprob⟩ := hprob (k * s) m (n + 1) k q₀ ((le_max_left _ _).trans hL) hm
    (by exact_mod_cast hn1) (by exact_mod_cast hn2) hscale
  rw [hLk] at hJμ
  have hT0 : 0 < 1 / T := one_div_pos.2 hT.1
  refine ⟨max q₀ p₁, fun P hP => ?_⟩
  obtain ⟨hP0, hP1⟩ := max_le_iff.mp hP
  obtain ⟨j', hj', hj, hstep⟩ := GridLower.steps_eq hq₀ hP0
  have hcast : (((2 ^ P - 1 : ℕ) : ℝ) + 1) = 2 ^ P := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    simp
  -- the weights
  obtain ⟨r₀, hr, hr', hrare⟩ := hprob P hP1 hP0 j' hj' hj (1 * s) (by positivity)
  have harm : IsArmScale v k s (1 / T / 2 ^ P) r₀ B 1 η m j' := by
    refine GridLower.disk_arms hk0 hρ hη h2 (by positivity)
      hs0 hK hB hKs hKs' hr hr' ?_ ?_
    · rw [hstep]
      exact hlow
    · rw [hstep, mul_div_assoc]
      exact hup
  have hμ : 0 < ρ * s ^ 3 := by positivity
  rw [hLk, ← hcast] at hrare
  rw [← hcast] at harm
  exact expand hc hv hp ht (hM u hc.mpos) hB harm (by positivity) ((div_le_one hμ).2 hJμ)
    hT.1 hj hrare (by nlinarith [side_small (sq_nonneg s) hKs'])

end Bulk.Pinned

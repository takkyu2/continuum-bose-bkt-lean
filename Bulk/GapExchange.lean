-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.TurnSeparate
public import Bulk.TurnScale
public import Bulk.ScanFlags
public import Bulk.GapScale
public import Bulk.GridLaw
import Bulk.Extraction
import Bulk.FlagProbability
import Bulk.FlagMix
public import Bulk.Profile
import Bulk.GridLowerScales
public import Bulk.GridLowerAssembly

/-!
# Extensive exchange on the time mesh for concentrated cores
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.Gap


open Turn Route Survive

variable [ThermalWindow] [Regime]

set_option maxHeartbeats 1250000 in
theorem exchange {b u : ℕ} {q C : ℝ} (hcal : Calibrated b u) (hq : 0 < q)
    (htoll : (b:ℝ)^6*(2*q) ≤ 1/8) (hC : 0 < C) :
    ∃ D ρ₁ : ℝ, 0 < D ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → 1/ρ < ρ₁ → IsLow ρ T →
      ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ (L : ℝ) (m n : ℕ), L₁ ≤ L →
        ∀ gas : Matter ρ m, (∀ x, C/ρ < ‖x‖ → gas.core x = 0) →
          ρ * L ^ 3 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 3 →
        ∃ p₀ : ℕ, ∀ p ≥ p₀,
          Tag.z gas.core L T m (2^p-1) (n := n+1) (fun _ => Turn.base b u D L) ≤
            Tag.z gas.core L T m (2^p-1) (n := n+1) longest := by
  let X := |Real.log (q/12)|
  have hX : 0 ≤ X := abs_nonneg _
  obtain ⟨K,B,H,ρa,A,a,κ,hK,hB8,hBR,hH,hρa,hA,ha,hκ,hprob⟩ := Scan.flags X 1 hX (by norm_num : (0:ℝ) < 1/4/2)
  have hu0 := energyUnit_pos
  have hu1 := energyUnit_ge
  have hB : 1 ≤ B := by linarith
  have hK0 : 0 < K := by linarith
  have hB0 : 0 < B := by linarith
  have hl := lowerConst_pos hB
  obtain ⟨M₁,hM₁,htr⟩ := trials_exist u (by positivity : 0 < min (lowerConst B/8) 1 / 8)
    (by linarith [min_le_right (lowerConst B/8) (1:ℝ)]) hq
  have hmarks : 3 * Real.exp (-(X*(8*M₁+1))) ≤ q/4 := by
    have hs : -(X*(8*M₁+1)) ≤ Real.log (q/12) := by
      have h1 : -Real.log (q/12) ≤ X := neg_le_abs _
      nlinarith [mul_nonneg hX (Nat.cast_nonneg M₁ (α:=ℝ))]
    linarith [(Real.le_log_iff_exp_le (by positivity)).mp hs]
  obtain ⟨J,K₁,hJ,_,_,hprob⟩ := hprob M₁ q hmarks
  have hJ0 : 0 < J := by linarith
  obtain ⟨ε,hε,hroom⟩ := room_size K₁ hB
  obtain ⟨η,hη,hex⟩ := exists_separated K₁ (q/16) (by positivity)
  obtain ⟨ρb,hρb,hz⟩ := choose_distance (possible hK0 hη B) hκ hε hC
  have ht : Filter.Tendsto (fun ρ : ℝ => A * Real.exp (-(a*ρ))) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop ha)).const_mul A
  obtain ⟨d,hd⟩ := Filter.eventually_atTop.mp (ht.eventually_le_const (show 0 < q/4 by positivity))
  refine ⟨K,min ρa (min ρb (1/(|d|+J))),by positivity,by positivity,fun ρ T hρ hρ1 hT => ?_⟩
  simp only [lt_min_iff] at hρ1
  obtain ⟨h1,h2,h3⟩ := hρ1
  rw [div_lt_div_iff₀ hρ (by positivity)] at h3
  have henv := hd ρ (by linarith [le_abs_self d])
  obtain ⟨r₀,hr,hr1,hrε,hrκ,hrC,hrD⟩ := hz ρ hρ h2
  have hu : 0 < energyScale ρ := energyUnit_pos
  have hprob := hprob ρ T hρ h1 (by linarith [abs_nonneg d]) hT henv
  obtain ⟨L₂, hL₂, hcells⟩ := GridLower.exists_cells hu hK0 100
  refine ⟨max (boxLength K) L₂, lt_max_of_lt_left (boxLength_pos K),
    fun L m n hL gas hg hn1 hn2 => ?_⟩
  let v := gas.core
  have hv := gas.rep hρ
  -- the cells
  obtain ⟨k, hk0, hk, hKs, hKs'⟩ := hcells L ((le_max_right _ _).trans hL)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have : NeZero k := ⟨hk.ne'⟩
  have hL0 : 0 < L := (boxLength_pos K).trans_le ((le_max_left _ _).trans hL)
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
  obtain ⟨hJμ, p₁, hprob⟩ := hprob (k * s) m (n + 1) k q₀ ((le_max_left _ _).trans hL) gas
    (by exact_mod_cast hn1) (by exact_mod_cast hn2) hscale
  rw [hLk] at hJμ
  have hT0 : 0 < 1 / T := one_div_pos.2 hT.1
  refine ⟨max q₀ p₁, fun P hP => ?_⟩
  obtain ⟨hP0,hP1⟩ := max_le_iff.mp hP
  obtain ⟨j', hj', hj, hstep⟩ := GridLower.steps_eq hq₀ hP0
  have hcast : (((2 ^ P - 1 : ℕ) : ℝ) + 1) = 2 ^ P := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    simp
  -- the weights
  have hrare := hprob P hP1 hP0 j' hj' hj r₀ hr hr1 hrκ
  have harm : ArmScale false v k s (1 / T / 2 ^ P) r₀ B ε η m j' := by
    refine arms gas hk0 hρ hη hB (by positivity)
      hs1 (by linarith [side_small (sq_nonneg s) hKs',sq_nonneg s] : s^2 ≤ 1024*K)
      ?_ ?_ hr hr1 (hrε.trans (le_mul_of_one_le_right hε.le hs1)) hrD
      (fun y hy => hg y (hrC.trans_lt hy))
    · rw [hstep]
      exact hlow
    · rw [hstep, mul_div_assoc]
      exact hup
  have hμ : 0 < ρ * s ^ 3 := by positivity
  rw [hLk, ← hcast] at hrare
  rw [← hcast] at harm
  exact narrow_grid hcal hv hq htoll htr hB
    (hex v k (n+1) m j' s _ r₀ B ε hv harm) harm (hroom _ hr hr1 hrε) hs1 hr1
    (by positivity) ((div_le_one hμ).2 hJμ) hT.1 hj hrare (by nlinarith [side_small (sq_nonneg s) hKs'])

end Bulk.Gap

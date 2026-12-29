-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.GridLower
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
# Extraction at fixed multiplicity for concentrated cores
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.Gap


variable [ThermalWindow] [Regime]

set_option maxHeartbeats 1250000 in
theorem cut {M : ℕ} {pe q R C : ℝ} (hM : 1 ≤ M) (hpe : 0 < pe) (hpe1 : pe < 1)
    (hq : 0 < q) (hR : 0 < R) (hC : 0 < C) :
    ∃ D ρ₁ : ℝ, 0 < D ∧ 0 < ρ₁ ∧ ∀ k₀ : ℕ, ∃ L₁ : ℝ, 0 < L₁ ∧
      ∀ ρ T, 0 < ρ → 1/ρ < ρ₁ → IsLow ρ T →
      ∀ (L : ℝ) (m n : ℕ), L₁ ≤ L →
        ∀ gas : Matter ρ m, (∀ x, C/ρ < ‖x‖ → gas.core x = 0) →
          ρ * L ^ 3 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 3 →
        ∃ p₀ : ℕ, ∀ p ≥ p₀,
          GridLower.Available gas.core ρ L T m (2^p - 1) n M 1 k₀ pe q R D := by
  let X := |Real.log (q/12)|
  have hX : 0 ≤ X := abs_nonneg _
  have ht' : (pe/3)^(M*1) ≤ pe/3 :=
    (pow_le_pow_of_le_one (by positivity) (by linarith) (Nat.mul_pos hM (by norm_num : 1 ≤ 1))).trans
      (by rw [pow_one])
  obtain ⟨ν,hν,hext⟩ := exists_extraction false (M*1) (Nat.mul_pos hM (by norm_num)) pe hpe hpe1 pe hpe ht'
  obtain ⟨K,B,H,ρa,A,a,κ,hK,hB8,hBR,hH,hρa,hA,ha,hκ,hprob⟩ := Scan.flags X R hX (half_pos hν)
  have hu0 := energyUnit_pos
  have hu1 := energyUnit_ge
  have hB : 1 ≤ B := by linarith
  have hK0 : 0 < K := by linarith
  have hB0 : 0 < B := by linarith
  obtain ⟨M₁,hM₁,_,hext⟩ := hext B hB
  have hmarks : 3 * Real.exp (-(X*(8*M₁+1))) ≤ q/4 := by
    have hs : -(X*(8*M₁+1)) ≤ Real.log (q/12) := by
      have h1 : -Real.log (q/12) ≤ X := neg_le_abs _
      nlinarith [mul_nonneg hX (Nat.cast_nonneg M₁ (α:=ℝ))]
    linarith [(Real.le_log_iff_exp_le (by positivity)).mp hs]
  let q₁ := q/4
  obtain ⟨J,K₁,hJ,_,_,hprob⟩ := hprob M₁ q hmarks
  have hJ0 : 0 < J := by linarith
  obtain ⟨ε,η,hε,hη,_,hext⟩ := hext K₁ q₁ (q/16) (by positivity)
    (.inl (by unfold q₁; linarith))
  obtain ⟨ρb,hρb,hz⟩ := choose_distance (possible hK0 hη B) hκ hε hC
  have ht : Filter.Tendsto (fun ρ : ℝ => A * Real.exp (-(a*ρ))) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop ha)).const_mul A
  obtain ⟨d,hd⟩ := Filter.eventually_atTop.mp (ht.eventually_le_const (show 0 < q/4 by positivity))
  refine ⟨J+K,min ρa (min ρb (1/(|d|+J))),by positivity,by positivity,fun k₀ => ?_⟩
  obtain ⟨L₂, hL₂, hcells⟩ := GridLower.exists_cells energyUnit_pos hK0 (max 100 k₀)
  refine ⟨max (boxLength K) L₂, lt_max_of_lt_left (boxLength_pos K),
    fun ρ T hρ hρ1 hT => ?_⟩
  simp only [lt_min_iff] at hρ1
  obtain ⟨h1,h2,h3⟩ := hρ1
  rw [div_lt_div_iff₀ hρ (by positivity)] at h3
  have henv := hd ρ (by linarith [le_abs_self d])
  obtain ⟨r₀,hr,hr1,hrε,hrκ,hrC,hrD⟩ := hz ρ hρ h2
  have hu : 0 < energyScale ρ := energyUnit_pos
  have hprob := hprob ρ T hρ h1 (by linarith [abs_nonneg d]) hT henv
  intro L m n hL gas hg hn1 hn2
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
  obtain ⟨p₂, hfine⟩ := GridLower.exists_fine hT0 n m
  refine ⟨max q₀ (max p₁ p₂), fun P hP => ?_⟩
  obtain ⟨hP0, hP1, hP2⟩ : q₀ ≤ P ∧ p₁ ≤ P ∧ p₂ ≤ P := by simpa only [max_le_iff] using hP
  obtain ⟨hstep1, hfine⟩ := hfine P hP2
  obtain ⟨j', hj', hj, hstep⟩ := GridLower.steps_eq hq₀ hP0
  have hcast : (((2 ^ P - 1 : ℕ) : ℝ) + 1) = 2 ^ P := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    simp
  -- the weights
  have hrare := hprob P hP1 hP0 j' hj' hj r₀ hr hr1 hrκ
  have harm : ArmScale false v k s (1 / T / 2 ^ P) r₀ B ε η m j' := by
    refine arms gas ((le_max_left _ _).trans hk0) hρ hη hB (by positivity)
      hs1 (by linarith [side_small (sq_nonneg s) hKs',sq_nonneg s] : s^2 ≤ 1024*K)
      ?_ ?_ hr hr1 (hrε.trans (le_mul_of_one_le_right hε.le hs1)) hrD
      (fun y hy => hg y (hrC.trans_lt hy))
    · rw [hstep]
      exact hlow
    · rw [hstep, mul_div_assoc]
      exact hup
  have hμ : 0 < ρ * s ^ 3 := by positivity
  obtain ⟨w, hw1, hw2⟩ := hext v k n m j' s (1 / T / 2 ^ P) r₀ (J / (ρ * s ^ 3)) hv harm
    (by positivity) ((div_le_one hμ).2 hJμ)
  have hw : GridLower.IsExtraction v k s (1 / T / (((2 ^ P - 1 : ℕ) : ℝ) + 1)) r₀
      (ν / 2) (J / (ρ * s ^ 3)) q₁ pe m j' n (M * 1) K₁ M₁ w := by
    rw [hcast]
    exact ⟨hw1, fun A b => (hw2 A b).1, fun A b => (hw2 A b).2.1, fun A b => (hw2 A b).2.2.1,
      fun A b => (hw2 A b).2.2.2⟩
  rw [hLk, ← hcast] at hrare
  -- There is room for at least Rβ disjoint blocks even as T approaches zero.
  let t : ℕ := 2 ^ (q₀ - 2)
  have ht : 1 ≤ t := Nat.one_le_two_pow
  have ht4 : 4 * t = 2 ^ q₀ := by
    rw [show 4 = 2 ^ 2 by norm_num, show t = 2 ^ (q₀ - 2) by rfl, ← pow_add,
      Nat.add_sub_of_le hq₀]
  have htJ : 2 * (t * (j' + 1)) ≤ 2 ^ P - 1 := by
    have hq : 4 * (t * (j' + 1)) = 2 ^ P := by
      rw [← mul_assoc, ht4, hj', ← pow_add, Nat.add_sub_of_le hP0]
    have : 0 < t * (j' + 1) := Nat.mul_pos ht (by omega)
    omega
  have hβ : 1 / T * R ≤ (t : ℝ) := by
    have hu' : 2 * (s ^ 2 / B) ≤ 1 / (4 * R) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hB0 (by positivity)]
      have hsbound := side_small (sq_nonneg s) hKs'
      have hx : 8 * s ^ 2 ≤ K := by linarith [sq_nonneg s]
      nlinarith [mul_le_mul_of_nonneg_left hx hR.le]
    have hq : (4 : ℝ) * t = 2 ^ q₀ := by exact_mod_cast ht4
    have hδ := hup.trans hu'
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hδ
    linarith
  exact ⟨k, inferInstance, s, t, j', J, r₀, ν/2, q₁, K₁, M₁, rfl, (le_max_right _ _).trans hk0,
    hs1, by nlinarith [side_small (sq_nonneg s) hKs'], ht, hβ, hJ0,
    by rw [Nat.cast_one,mul_one]; linarith, htJ, by rw [hcast]; exact hfine, hj, w, hw, hrare⟩

end Bulk.Gap

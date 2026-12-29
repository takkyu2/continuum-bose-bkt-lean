-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.PackingUniform
public import Bulk.PackingRoom

public import Bulk.ManyArms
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
# Packed arms for any fixed rank with a superlinear error exponent
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.Gap


open Turn Route Survive
open Cut Limit

set_option maxHeartbeats 1500000 in
theorem rank_exchange (zRank : ℕ) [NeZero zRank] [ThermalWindow] [Regime] {b : ℕ} {q C V : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (htoll : (b:ℝ)^6 * (2*q) ≤ Surge.η) (hC : 0 < C) (hV : 0 < V) :
    ∃ D ξ A a : ℝ, 0 < D ∧ 0 < ξ ∧ 0 < A ∧ 0 < a ∧ ∀ u, Many.Strong zRank b u →
      ∀ ρ T, 0 < ρ → (u:ℝ)/ρ < ξ → IsLow ρ T → A*Real.exp (-(a*ρ)) ≤ q/4 →
      ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ (L : ℝ) (m n : ℕ), L₁ ≤ L →
        ∀ gas : Matter ρ m, (∀ x, C/ρ < ‖x‖ → gas.core x = 0) →
          (∀ x, gas.core x ≤ ENNReal.ofReal (V*ρ^2)) →
          ρ * L ^ 3 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 3 →
        ∃ p₀ : ℕ, ∀ p ≥ p₀,
          ∀ E : Pinned.Event, Many.rankBound zRank E L (gridKernel (ι := Fin (n+1)) (energy gas.core L m)
            (1/T/(((2^p-1:ℕ):ℝ)+1)) (2^p-1)) (Surge.quota b u D L)
            (Surge.quota b u D L * Surge.shock (L/Surge.basis b D)) := by
  let X := |Real.log (q/12)|
  have hX : 0 ≤ X := abs_nonneg _
  obtain ⟨K,B,H,ρa,A,a,κ,hK,hB8,hBR,hH,hρa,hA,ha,hκ,hprob⟩ := Scan.flags X 1 hX (by norm_num : (0:ℝ) < 1/4/2)
  have hu0 := energyUnit_pos
  have hu1 := energyUnit_ge
  have hB : 1 ≤ B := by linarith
  have hK0 : 0 < K := by linarith
  have hB0 : 0 < B := by linarith
  have hl := lowerConst_pos hB
  obtain ⟨M,_,htr⟩ := trials_linear (by positivity : 0 < min (lowerConst B/8) 1 / 8)
    (by linarith [min_le_right (lowerConst B/8) (1:ℝ)]) hq hq'
  let D := H*(8*(M:ℝ)+1)
  have hD : 0 < D := by unfold D;positivity
  obtain ⟨κ',hκ',hκκ,hroom⟩ := room_fraction hκ hB
  obtain ⟨α,ρb,hα,hρb,hz⟩ := Packing.uniform hB hV hκ' hC
    (possible hK0 one_pos B) (by positivity : 0 < 2048*K) (by positivity : 0 < q/16)
  refine ⟨K,min (min ρa ρb) (min 1 α / D),A,a,hK0,by positivity,hA,ha,
    fun u hstrong ρ T hρ hρ1 hT henv => ?_⟩
  have hcal := hstrong.cal
  obtain ⟨t₀,ht₀⟩ := hstrong.large hq.le htoll
  let M₁ := M*u
  have hmarks : 3 * Real.exp (-(X*(8*M₁+1))) ≤ q/4 := by
    have hs : -(X*(8*M₁+1)) ≤ Real.log (q/12) := by
      have h1 : -Real.log (q/12) ≤ X := neg_le_abs _
      linarith only [h1,mul_nonneg hX (Nat.cast_nonneg M₁ (α:=ℝ))]
    linarith [(Real.le_log_iff_exp_le (by positivity)).mp hs]
  obtain ⟨J,K₁,hJ,hJ',hK₁,hprob⟩ := hprob M₁ q hmarks
  have hJ0 : 0 < J := by linarith
  have hu' : 1 ≤ (u:ℝ) := by exact_mod_cast (show 1 ≤ u from hcal.mpos)
  have hD' : H * (8 * M₁ + 1) ≤ D * u := by
    unfold D M₁
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left hu' hH.le]
  obtain ⟨hl,hx⟩ := lt_min_iff.mp hρ1
  obtain ⟨h1,h2⟩ := lt_min_iff.mp ((div_le_div_of_nonneg_right hu' hρ.le).trans_lt hl)
  have hJρ : D*u ≤ ρ := by
    rw [div_lt_div_iff₀ hρ hD] at hx
    linarith only [hx,mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) α) hρ.le]
  have hKρ : (K₁:ℝ) ≤ α*ρ := by
    rw [div_lt_div_iff₀ hρ hD] at hx
    linarith only [hx,hK₁.trans hD',mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) α) hρ.le]
  have hKρ' : (K₁:ℝ) ≤ ρ := by linarith [hK₁.trans hD']
  obtain ⟨r₀,hr,hr1,hrκ,hrC,hrD,hex⟩ := hz ρ hρ h2
  have hu : 0 < energyScale ρ := energyUnit_pos
  have hprob := hprob ρ T hρ h1 (hJ'.trans (hD'.trans hJρ)) hT henv
  obtain ⟨L₂, hL₂, hcells⟩ := GridLower.exists_cells hu hK0 100
  refine ⟨max (max (boxLength K) L₂) ((b:ℝ)^(Route.height t₀)*K), lt_max_of_lt_left (lt_max_of_lt_left (boxLength_pos K)),
    fun L m n hL gas hg height hn1 hn2 => ?_⟩
  obtain ⟨hL,hlarge⟩ := max_le_iff.mp hL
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
    nlinarith only [hl,hs0]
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
  have hrare := hprob P hP1 hP0 j' hj' hj r₀ hr hr1 (hrκ.le.trans hκκ)
  have harm : ArmScale false v k s (1 / T / 2 ^ P) r₀ B 1 1 m j' := by
    refine arms gas hk0 hρ one_pos hB (by positivity)
      hs1 (by linarith only [side_small (sq_nonneg s) hKs',sq_nonneg s,hK0] : s^2 ≤ 1024*K)
      ?_ ?_ hr hr1 (by linarith) hrD
      (fun y hy => hg y (hrC.trans_lt hy))
    · rw [hstep]
      exact hlow
    · rw [hstep, mul_div_assoc]
      exact hup
  have hμ : 0 < ρ * s ^ 3 := by positivity
  rw [hLk, ← hcast] at hrare
  rw [← hcast] at harm
  have he : (j'+1:ℝ)*(1/T/(((2^P-1:ℕ):ℝ)+1)) ≤ 2048*K :=
    harm.time_upper.trans ((div_le_self (by positivity) hB).trans
      (by linarith only [side_small (sq_nonneg s) hKs',sq_nonneg s,hK0]))
  exact Many.short_grid hcal hv hq ht₀ (htr u hcal.mpos) hB
    (hex hv (gas.total hρ) hg height hKρ hs1 he harm)
    harm (hroom hr hrκ hKρ') hs1 hr1
    (by positivity) ((div_le_one hμ).2 hJμ) hT.1 hj hrare (by linarith only [side_small (sq_nonneg s) hKs',show 256 ≤ s^2 from side_large (hK.trans hKs),sq_nonneg (s-1)])
    hlarge

end Bulk.Gap

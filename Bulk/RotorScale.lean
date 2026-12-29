-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.RotorExtract
public import Bulk.PackingUniform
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
# Allocating spatial groups and time blocks for concentrated cores
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.Gap


-- Both parameters vary with the prescribed temperature ceiling and the input potential.
variable [ThermalWindow] [Regime]

set_option maxHeartbeats 1700000 in
theorem rotor_cut {M : ℕ} {pe q R C V : ℝ} (hM : 1 ≤ M) (hpe : 0 < pe) (hpe1 : pe < 1)
    (hq : 0 < q) (hR : 0 < R) (hC : 0 < C) (hV : 0 < V) :
    ∃ D ξ A a : ℝ, 0 < D ∧ 0 < ξ ∧ 0 < A ∧ 0 < a ∧ ∀ k₀ : ℕ, ∃ L₁ : ℝ, 0 < L₁ ∧
      ∀ u : ℕ, 1 ≤ u →
      ∀ ρ T, 0 < ρ → (u:ℝ)/ρ < ξ → IsLow ρ T → A*Real.exp (-(a*ρ)) ≤ q/4 →
      ∀ (L : ℝ) (m n : ℕ), L₁ ≤ L →
        ∀ gas : Matter ρ m, (∀ x, C/ρ < ‖x‖ → gas.core x = 0) →
          (∀ x, gas.core x ≤ ENNReal.ofReal (V*ρ^2)) →
          ρ * L ^ 3 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 3 →
        ∃ p₀ : ℕ, ∀ p ≥ p₀,
          Roll.Available gas.core ρ L T m (2^p - 1) n M u k₀ pe q R D := by
  let X := |Real.log (q/12)|
  have hX : 0 ≤ X := abs_nonneg _
  have ht' : (pe/3)^M ≤ pe/3 :=
    (pow_le_pow_of_le_one (by positivity) (by linarith) hM).trans (by rw [pow_one])
  obtain ⟨ν,hν,_,hlaw⟩ := Choice.admits M hM pe hpe hpe1 pe hpe ht'
  obtain ⟨K,B,H,ρa,A,a,κ,hK,hB8,hBR,hH,hρa,hA,ha,hκ,hprob⟩ := Scan.flags X R hX (half_pos hν)
  have hu0 := energyUnit_pos
  have hu1 := energyUnit_ge
  have hB : 1 ≤ B := by linarith
  have hK0 : 0 < K := by linarith
  have hB0 : 0 < B := by linarith
  obtain ⟨m₁,hm₁,_,hlaw⟩ := hlaw _ (Survive.lowerConst_pos hB)
  let q₁ := q/4
  let D := H*(8*(m₁:ℝ)+1)
  have hD : 0 < D := by unfold D;positivity
  let κ' := min κ (ν/64)
  have hκ' : 0 < κ' := lt_min hκ (by positivity)
  have hκκ : κ' ≤ κ := min_le_left _ _
  have hκν : κ' ≤ ν/64 := min_le_right _ _
  obtain ⟨α,ρb,hα,hρb,hz⟩ := Packing.uniform hB hV hκ' hC
    (lt_max_of_lt_left (possible hK0 one_pos B) : 0 < max (needed K B 1) 1)
    (by positivity : 0 < 2048*K) (by positivity : 0 < q/16)
  refine ⟨D+K,min (min ρa ρb) (min 1 α / D),A,a,by positivity,by positivity,hA,ha,
    fun k₀ => ?_⟩
  obtain ⟨L₂, hL₂, hcells⟩ := GridLower.exists_cells energyUnit_pos hK0 (max 100 k₀)
  refine ⟨max (boxLength K) L₂, lt_max_of_lt_left (boxLength_pos K),
    fun u hu ρ T hρ hρ1 hT henv => ?_⟩
  let M₁ := m₁*u
  have hmarks : 3 * Real.exp (-(X*(8*M₁+1))) ≤ q/4 := by
    have hs : -(X*(8*M₁+1)) ≤ Real.log (q/12) := by
      have h1 : -Real.log (q/12) ≤ X := neg_le_abs _
      linarith only [h1,mul_nonneg hX (Nat.cast_nonneg M₁ (α:=ℝ))]
    linarith [(Real.le_log_iff_exp_le (by positivity)).mp hs]
  obtain ⟨J,K₁,hJ,hJ',hK₁,hprob⟩ := hprob M₁ q hmarks
  have hJ0 : 0 < J := by linarith
  have hu' : 1 ≤ (u:ℝ) := by exact_mod_cast (show 1 ≤ u from hu)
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
  obtain ⟨hrD,hrD'⟩ := max_le_iff.mp hrD
  have hrν : r₀ ≤ ν := by
    linarith only [hrκ,hκν,mul_le_mul_of_nonneg_right hrD' hr.le,hν]
  have hdel : (K₁:ℝ) * (64*r₀^3) ≤ ν := by
    linarith only [hrκ,hκν,mul_le_mul_of_nonneg_right hKρ' (pow_nonneg hr.le 3)]
  intro L m n hL gas hg height hn1 hn2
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
  obtain ⟨p₂, hfine⟩ := GridLower.exists_fine hT0 n m
  refine ⟨max q₀ (max p₁ p₂), fun P hP => ?_⟩
  obtain ⟨hP0, hP1, hP2⟩ : q₀ ≤ P ∧ p₁ ≤ P ∧ p₂ ≤ P := by simpa only [max_le_iff] using hP
  obtain ⟨hstep1, hfine⟩ := hfine P hP2
  obtain ⟨j', hj', hj, hstep⟩ := GridLower.steps_eq hq₀ hP0
  have hcast : (((2 ^ P - 1 : ℕ) : ℝ) + 1) = 2 ^ P := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    simp
  -- the weights
  have hrare := hprob P hP1 hP0 j' hj' hj r₀ hr hr1 (hrκ.le.trans hκκ)
  have harm : ArmScale false v k s (1 / T / 2 ^ P) r₀ B 1 1 m j' := by
    refine arms gas ((le_max_left _ _).trans hk0) hρ one_pos hB (by positivity)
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
  have hw₀ : Batch.Layer k K₁ M m₁ s r₀ ν (Survive.lowerConst B) pe := by
    have hks : (K₁:ℝ)*(64*r₀^3) ≤ ν*s^3 :=
      hdel.trans (le_mul_of_one_le_right hν.le (one_le_pow₀ hs1))
    refine ⟨hs0,hr,hr1.trans hs1,hpe.le,hks,hm₁,hlaw k K₁ s r₀ (by omega) hs0 hr
      (hrν.trans (le_mul_of_one_le_right hν.le hs1)) hks⟩
  obtain ⟨w,hw⟩ := Roll.extract (n:=n) (α:=J/(ρ*s^3)) (q₁:=q₁)
    hν hB (by positivity : 0 < q/16) (by unfold q₁;linarith)
    hv harm (by positivity) ((div_le_one hμ).2 hJμ)
    (hex hv (gas.total hρ) hg height hKρ hs1 he harm) (show 1 ≤ u by exact_mod_cast hu') hw₀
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
      linarith only [hBR,mul_le_mul_of_nonneg_left hx hR.le]
    have hq : (4 : ℝ) * t = 2 ^ q₀ := by exact_mod_cast ht4
    have hδ := hup.trans hu'
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hδ
    linarith
  exact ⟨k, inferInstance, s, t, j', J, r₀, ν/2, q₁, K₁, M₁, rfl, (le_max_right _ _).trans hk0,
    hs1, by nlinarith only [hD,side_small (sq_nonneg s) hKs',show 256 ≤ s^2 from side_large (hK.trans hKs),sq_nonneg (s-1)], ht, hβ, hJ0,
    by linarith only [hJ'.trans hD',mul_pos hK0 (one_pos.trans_le hu')], htJ, by rw [hcast]; exact hfine, hj, w, hw, hrare⟩

end Bulk.Gap

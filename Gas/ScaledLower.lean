module

public import Gas.ScaledCut
import Gas.ScoreMix

/-! # Winding and open paths on the same cut, with explicit density powers -/

public section

open Filter
open scoped ENNReal

namespace BoseGas2D.Gas

variable [ThermalWindow]
open Rates

set_option maxHeartbeats 700000 in
theorem exists_grid_lower :
    ∃ ρ₀ d a W L₁ : ℝ, 1 ≤ ρ₀ ∧ 0 < d ∧ 0 < a ∧ 0 < W ∧ 0 < L₁ ∧
      ∀ ρ ≥ ρ₀, ∀ T, IsLow ρ T →
      ∀ (L : ℝ) (m n : ℕ), L₁ ≤ L → 1 ≤ m → ρ * L ^ 2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 2 →
        ∃ p₀ : ℕ, ∀ p ≥ p₀,
          ENNReal.ofReal (4 * ρ * a / T) * gridPart (disk ρ) L T m (2 ^ p - 1) (n + 1) ≤
             gridSecond (disk ρ) L T m (2 ^ p - 1) (n + 1) ∧
          ∀ x z : Plane, ENNReal.ofReal (d * ρ * (1 + torusNorm L z) ^ (-(W/ρ) : ℝ)) *
              gridPart (disk ρ) L T m (2 ^ p - 1) (n + 1) ≤ gridOpen (disk ρ) L T m (2 ^ p - 1) n x (x + z) := by
  obtain ⟨M,c,W,k₀,hM,hc,hW,h⟩ := scaled_mix
  obtain ⟨D,ξ,hD,hξ,hcuts⟩ := scaled_cut hM one_pos
  obtain ⟨L₁,hL₁,hcuts⟩ := hcuts k₀
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.mp (h.and hcuts)
  let ω := 4*W/ξ
  have hω : 0 < ω := by unfold ω; positivity
  refine ⟨max 1 (max ω (4*(b₀+1)/ξ)), c/(128*D), ξ*c/16, ω, L₁, le_max_left _ _,
    by positivity,by positivity,hω,hL₁,fun ρ hρ₀ T hT => ?_⟩
  obtain ⟨hρ1,hωρ,hξρ⟩ := (show 1 ≤ ρ ∧ ω ≤ ρ ∧ 4*(b₀+1)/ξ ≤ ρ by simpa only [max_le_iff] using hρ₀)
  have hρ : 0 < ρ := one_pos.trans_le hρ1
  rw [div_le_iff₀ hξ] at hξρ
  let b : ℕ := ⌊ξ * ρ / 2⌋₊
  have hb' : ξ * ρ / 4 ≤ (b : ℝ) := by
    have hfloor : ξ * ρ / 2 < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith [(Nat.cast_nonneg b₀ : (0:ℝ) ≤ b₀)]
  have hb0 : 0 < (b:ℝ) := lt_of_lt_of_le (by positivity) hb'
  have hb : b₀ ≤ b := by exact_mod_cast (show (b₀:ℝ) ≤ b by linarith)
  have hB : (b : ℝ) / ρ < ξ := by
    rw [div_lt_iff₀ hρ]
    have : (b : ℝ) ≤ ξ * ρ / 2 := Nat.floor_le (by positivity)
    nlinarith
  have hw : W * step b ≤ ω/ρ := by
    unfold step ω
    field_simp
    linarith [mul_le_mul_of_nonneg_left hb' hW.le]
  have hσ : 0 < ω/ρ := by positivity
  have hσ1 : ω/ρ ≤ 1 := (div_le_one hρ).mpr hωρ
  have hmix := (hb₀ b hb).1 _ hw
  have H := (hb₀ b hb).2 ρ T hρ hB hT
  intro L m n hL hm hn1 hn2
  obtain ⟨p₀,hp₀⟩ := H L m n hL hm hn1 hn2
  refine ⟨p₀,fun p hp => ?_⟩
  obtain ⟨k,inst,s,t,j',J,r₀,ν,q₁,K₁,M₁,rfl,hk0,hs1,_,ht,hβ,hJ0,hJD,htJ,hfine,hj,w,he,hrare⟩ :=
    hp₀ p hp
  have hs0 : 0 < s := by linarith
  have hT0 := hT.1
  have hpb : 0 < step b := by unfold step; positivity
  obtain ⟨h5,h6⟩ := GridLower.lower_bounds hσ hσ1 (Disk.repulsive hρ) hs1 hT0 hj ht htJ
    hfine (mul_pos hb0 hc) (by positivity) (b := 1) (by positivity)
    (hmix k hk0) (by rw [Nat.mul_one]; exact he) hrare
  refine ⟨le_trans (mul_le_mul_left ?_ _) h5, fun x z =>
    le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) (h6 rfl x z)⟩
  · rw [Nat.cast_one,one_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_right hβ (by positivity)))
    field_simp
    linarith [mul_le_mul_of_nonneg_left hb' hc.le]
  · have hz : 0 ≤ torusNorm (k * s) z := Real.iInf_nonneg fun _ => norm_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    field_simp
    nlinarith

end BoseGas2D.Gas

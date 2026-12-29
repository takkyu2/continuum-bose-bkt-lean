-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.SurviveDefs
public import Bulk.Soft
import Bulk.Continuum
import Bulk.UnfoldLegs

/-!
# The scales of the grid of cells and of the time grid

For high densities, large volumes and fine time grids there are cells of side `s` with `s² u ≈ K` and
arms of a dyadic part of the period with a length `≈ s²/B`.
-/

public section

open MeasureTheory Set
open scoped ENNReal


namespace Bulk.GridLower

variable [ThermalWindow]

/-! ### High densities -/

theorem time_bound {K B ρ T s : ℝ} (hK : 256 * energyUnit ≤ K) (hB : 8 * K ≤ B)
    (hT : IsLow ρ T) (hs : s ^ 2 * energyScale ρ ≤ 4 * K) : 4 * (s ^ 2 / B) ≤ 1 / T := by
  have hunit := energyUnit_pos
  have hKK : 0 < K := by linarith
  have hB0 : 0 < B := by linarith
  have hsT := mul_le_mul_of_nonneg_left hT.2.1 (sq_nonneg s)
  rw [← mul_div_assoc, div_le_div_iff₀ hB0 hT.1]
  unfold energyScale at hs
  linarith

/-! ### Large volumes -/

theorem exists_cells {u K : ℝ} (hu : 0 < u) (hK : 0 < K) (k₀ : ℕ) :
    ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ L, L₁ ≤ L → ∃ k : ℕ, k₀ ≤ k ∧ 0 < k ∧
      K ≤ (L / k) ^ 2 * u ∧ (L / k) ^ 2 * u ≤ 4 * K := by
  set θ := √(u / K) with hθ
  have hθ0 : 0 < θ := Real.sqrt_pos.2 (by positivity)
  have hθ2 : θ ^ 2 = u / K := Real.sq_sqrt (by positivity)
  refine ⟨(k₀ + 2) / θ, by positivity, fun L hL => ?_⟩
  rw [div_le_iff₀ hθ0] at hL
  have hk0 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
  have h1 : (⌊L * θ⌋₊ : ℝ) ≤ L * θ := Nat.floor_le (by linarith)
  have h2 : L * θ < ⌊L * θ⌋₊ + 1 := Nat.lt_floor_add_one _
  have h3 : k₀ + 1 ≤ ⌊L * θ⌋₊ := Nat.le_floor (by push_cast; linarith)
  generalize ⌊L * θ⌋₊ = k at h1 h2 h3
  have h4 : ((k₀ : ℝ) + 1) ≤ k := by exact_mod_cast h3
  have hk : (0 : ℝ) < k := by linarith
  have h5 : (L * θ) ^ 2 = L ^ 2 * u / K := by rw [mul_pow, hθ2, mul_div_assoc]
  have h6 : (k : ℝ) ^ 2 * K ≤ L ^ 2 * u := by
    rw [← le_div_iff₀ hK, ← h5]
    gcongr
  have h7 : L ^ 2 * u ≤ 4 * k ^ 2 * K := by
    rw [← div_le_iff₀ hK, ← h5]
    nlinarith
  refine ⟨k, by omega, by omega, ?_, ?_⟩
  · rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  · rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

/-! ### The time grid -/

theorem exists_dyadic {a x : ℝ} (ha : 0 < a) (h : 4 * a ≤ x) :
    ∃ q₀ : ℕ, 2 ≤ q₀ ∧ a ≤ x / 2 ^ q₀ ∧ x / 2 ^ q₀ ≤ 2 * a := by
  have h1 : 4 ≤ x / a := (le_div_iff₀ ha).2 h
  obtain ⟨q₀, h2, h3⟩ := exists_nat_pow_near (by linarith : 1 ≤ x / a) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨q₀, ?_, ?_, ?_⟩
  · by_contra hq
    have h4 : (2 : ℝ) ^ (q₀ + 1) ≤ 2 ^ 2 := pow_le_pow_right₀ one_le_two (by omega)
    linarith
  · rw [le_div_iff₀ ha] at h2
    rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ ha, pow_succ] at h3
    rw [div_le_iff₀ (by positivity)]
    linarith

theorem exists_fine {b : ℝ} (hb : 0 < b) (n m : ℕ) : ∃ p₀ : ℕ, ∀ p ≥ p₀,
    b / 2 ^ p ≤ 1 ∧ b / 2 ^ p * ((n : ℝ) + 1) ^ 2 * m ≤ 1 / 2 := by
  obtain ⟨p₀, hp₀⟩ := pow_unbounded_of_one_lt (b + 2 * (b * ((n : ℝ) + 1) ^ 2 * m))
    (one_lt_two : (1 : ℝ) < 2)
  refine ⟨p₀, fun p hp => ?_⟩
  have h1 : (2 : ℝ) ^ p₀ ≤ 2 ^ p := pow_le_pow_right₀ one_le_two hp
  have h2 : 0 ≤ b * ((n : ℝ) + 1) ^ 2 * m := by positivity
  constructor
  · rw [div_le_one (by positivity)]
    linarith
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

/-- The numbers of steps. -/
theorem steps_eq {q₀ p : ℕ} (hq : 2 ≤ q₀) (hp : q₀ ≤ p) : ∃ j' : ℕ, j' + 1 = 2 ^ (p - q₀) ∧
    2 * (j' + 1) ≤ 2 ^ p - 1 ∧ ∀ b : ℝ, ((j' : ℝ) + 1) * (b / 2 ^ p) = b / 2 ^ q₀ := by
  have h0 : 0 < 2 ^ (p - q₀) := by positivity
  have h1 : 2 ^ p = 2 ^ (p - q₀) * 2 ^ q₀ := by rw [← pow_add, Nat.sub_add_cancel hp]
  have h2 : 2 ^ 2 ≤ 2 ^ q₀ := Nat.pow_le_pow_right (by norm_num) hq
  refine ⟨2 ^ (p - q₀) - 1, by omega, ?_, fun b => ?_⟩
  · have h3 : 2 ^ (p - q₀) * 2 ^ 2 ≤ 2 ^ p := h1 ▸ Nat.mul_le_mul_left _ h2
    omega
  · have h3 : (((2 ^ (p - q₀) - 1 : ℕ) : ℝ) + 1) = 2 ^ (p - q₀) := by
      rw [Nat.cast_sub h0]
      simp
    have h4 : (2 : ℝ) ^ p = 2 ^ (p - q₀) * 2 ^ q₀ := by exact_mod_cast h1
    rw [h3, h4]
    field_simp

/-! ### The conditions for the arms -/

theorem disk_arms [Profile] {k j m : ℕ} {ρ K s B h r₀ ε η : ℝ} (hk : 100 ≤ k) (hρ : 0 < ρ)
    (hη : 0 < η) (hlarge : 1 / ρ < η / (2048 * K)) (hh : 0 < h)
    (hs : 0 < s) (hK : 256 * energyUnit ≤ K) (hB : 1 ≤ B)
    (hKs : K ≤ s ^ 2 * energyScale ρ) (hKs' : s ^ 2 * energyScale ρ ≤ 4 * K)
    (hr : 0 < r₀) (hr' : r₀ ≤ ε * s)
    (hlow : s ^ 2 / B ≤ (j + 1) * h) (hup : (j + 1) * h ≤ 2 * s ^ 2 / B) :
    IsArmScale (softCore ρ) k s h r₀ B ε η m j := by
  have hu := energyUnit_pos
  have hl := side_large (hK.trans hKs)
  have ht := side_small (sq_nonneg s) hKs'
  have hs1 : 1 ≤ s := by nlinarith
  have h1 : (j + 1 : ℝ) * h ≤ 2048 * K :=
    hup.trans ((div_le_self (by positivity) hB).trans (by linarith))
  have h2 : ((j + 1 : ℝ) * h) / ρ ≤ η := by
    rw [div_lt_div_iff₀ hρ (by linarith : 0 < 2048 * K)] at hlarge
    rw [div_le_iff₀ hρ]
    linarith
  have hk' : (100:ℝ) ≤ k := by exact_mod_cast hk
  have hside : 2 < k * s := by nlinarith
  have hrange (z : Space) (hz : s < torusNorm (k*s) z) : pairValue (softCore ρ) (k*s) z = 0 := by
    rw [pairValue_eq (v := softCore ρ) (fun _ => by rw [softCore,softCore,Profile.even])]
    have ht (u : Fin 3 → ℤ) : 1 < ‖z + period (k*s) u‖ :=
      (hs1.trans_lt hz).trans_le (ciInf_le ⟨0,by rintro _ ⟨v,rfl⟩; exact norm_nonneg _⟩ u)
    simp only [fun u => Soft.range_core ρ _ (ht u),tsum_zero]
  exact ⟨hk, hs, hh, hr, hr', hlow, hup, hrange,
    fun _ w w' => by
      linarith [(Soft.leg_energy_le hρ hh.le hside m w w').trans h2,
        Real.add_one_le_exp (-legEnergy (softCore ρ) (k * s) h m w w')],
    fun a a' z z' _ _ _ _ => Soft.pair_defect hρ hh h2 _ _ hside _ a a' z z'⟩

end Bulk.GridLower

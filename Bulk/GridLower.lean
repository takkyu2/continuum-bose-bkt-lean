-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.LocalRequirement
public import Bulk.GridLaw
import Bulk.Extraction
import Bulk.FlagProbability
import Bulk.FlagMix
public import Bulk.Profile
import Bulk.GridLowerScales
public import Bulk.GridLowerAssembly

/-!
# Lower bounds on the time grid at low temperature

Proposition 8.1 and Proposition 6.1 together, on the time grid and for the truncated interaction.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk

variable [Profile]

variable [ThermalWindow] [Local.Access]

open Bulk.Cubic (Vertex)

/-- Low-temperature extraction on an arbitrary fine dyadic grid.
The lower bound on the number of cells may depend on density and temperature. -/
def GridLower.Available (v : Space → ℝ≥0∞) (ρ L T : ℝ) (m j n M b k₀ : ℕ)
    (pe q R D : ℝ) : Prop :=
  ∃ (k : ℕ) (_ : NeZero k) (s : ℝ) (t j' : ℕ) (J r₀ ν q₁ : ℝ) (K₁ M₁ : ℕ),
    L = k*s ∧ k₀ ≤ k ∧ 1 ≤ s ∧ s ≤ D ∧ 1 ≤ t ∧ 1 / T * R ≤ t ∧ 0 < J ∧ J ≤ D*b ∧
    2 * (t * (j'+1)) ≤ j ∧ 1 / T / (j+1) * ((n:ℝ)+1)^2 * m ≤ 1/2 ∧
    ∃ (hj : 2 * (j'+1) ≤ j)
      (w : Finset (Vertex k) → (Fin (n+1) → Space) → (Fin (n+1) → Space) → ℝ≥0∞),
      GridLower.IsExtraction v k s (1 / T / (j+1)) r₀ ν (J/(ρ*s^3)) q₁ pe m j' n (M*b) K₁ M₁ w ∧
      ∀ V : Finset (Vertex k), gridMean v (k*s) T m (fun w : Legs (n+1) j =>
        flagBound v k s (1/T/(j+1)) r₀ ν (J/(ρ*s^3)) q₁ m K₁ M₁ V (fun i => firstArm hj (w i))
          (fun i => secondArm hj (w i)) fun i => secondAnchor hj (w i)) ≤ ENNReal.ofReal (q^V.card)

set_option maxHeartbeats 1400000 in
theorem calibrated_cut {M : ℕ} {r X w R : ℝ} (hM : 1 ≤ M) (hr : 0 < r)
    (hX : 0 ≤ X) (hw : 0 < w) (hR : 0 < R) :
    ∃ D ρ₁ A a : ℝ, 0 < D ∧ 0 < ρ₁ ∧ 0 < A ∧ 0 < a ∧ ∀ b : ℕ, 1 ≤ b →
      ∀ pe q, 0 < pe → pe < 1 → (r / 3) ^ (M*b) ≤ pe / 3 →
      3 * Real.exp (-(X*b)) ≤ q/4 → (4*w ≤ q/4 ∨ (w ≤ 1/128 ∧ (1/2:ℝ)^b ≤ q/4)) →
      ∀ ρ T, 0 < ρ → (b : ℝ) / ρ < ρ₁ → IsLow ρ T → A * Real.exp (-(a*ρ)) ≤ q/4 → ∀ k₀ : ℕ, ∃ L₁ : ℝ, 0 < L₁ ∧
      ∀ (L : ℝ) (m n : ℕ), L₁ ≤ L → 1 ≤ m → ρ * L ^ 3 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 3 →
        ∃ p₀ : ℕ, ∀ p ≥ p₀,
          GridLower.Available (softCore ρ) ρ L T m (2^p - 1) n M b k₀ pe q R D := by
  obtain ⟨K,B,H,ρa,A,a,hK,hB8,hBR,hH,hρa,hA,ha,hprob⟩ := exists_flag_probability X R hX
  have hu0 := energyUnit_pos
  have hu1 := energyUnit_ge
  have hB : 1 ≤ B := by linarith
  let S := Choice.trials r (Survive.lowerConst B)
  let D := H * (8 * (S : ℝ) * M + 1)
  let Q := (min (w / 3) (1 / 2)) ^ 2
  have hD : 0 < D := by unfold D; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  have hK0 : 0 < K := by linarith
  have hB0 : 0 < B := by linarith
  refine ⟨D + K, min (min ρa (1 / D)) (Q / (2048 * K * 8 * D)),
    A,a,by positivity, by positivity,hA,ha, fun b hb pe q hpe hpe1 htrial hmarks hq ρ T hρ hρ1 hT henv k₀ => ?_⟩
  let q₁ := q/4
  let v := softCore ρ
  have hv : IsRepulsive v := Soft.repulsive hρ
  obtain ⟨ν, hν, hext⟩ := exists_extraction true (M * b) (Nat.mul_pos hM hb) pe hpe hpe1 r hr htrial
  obtain ⟨M₁, _, hM₁, hext⟩ := hext B hB
  have hbM : b ≤ M₁ := by
    rw [hM₁]
    exact (Nat.le_mul_of_pos_left b hM).trans
      (Nat.le_mul_of_pos_left _ (Choice.trials_spec hr (Survive.lowerConst_pos hB)).1)
  have hmarks' : 3 * Real.exp (-(X*(8*M₁+1))) ≤ q/4 := by
    have hbM' : (b:ℝ) ≤ 8*M₁+1 := by exact_mod_cast (by omega : b ≤ 8*M₁+1)
    refine le_trans ?_ hmarks
    gcongr
  obtain ⟨J, K₁, hJ, hJ', hK₁, hprob⟩ := hprob (ν / 2) (half_pos hν) M₁ q hmarks'
  obtain ⟨ε, η, hε, hη, hη', hext⟩ := hext K₁ q₁ w hw
    (hq.imp_right fun ⟨h,h'⟩ => ⟨h,(pow_le_pow_of_le_one (by norm_num) (by norm_num) hbM).trans h'⟩)
  have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hb0 : 0 < (b : ℝ) := by linarith
  have hJ0 : 0 < J := by linarith
  have hD' : H * (8 * M₁ + 1) ≤ D * b := by
    change M₁ = S * (M * b) at hM₁
    rw [hM₁, Nat.cast_mul, Nat.cast_mul]
    unfold D
    linarith only [mul_le_mul_of_nonneg_left hb' hH.le]
  have hJD := hJ'.trans hD'
  simp only [lt_min_iff] at hρ1
  obtain ⟨⟨h1',hJρ⟩, h2'⟩ := hρ1
  have h1 := (div_le_div_of_nonneg_right hb' hρ.le).trans_lt h1'
  rw [div_lt_div_iff₀ hρ hD] at hJρ
  have h2 : 1 / ρ < η / (2048 * K) := by
    rw [div_lt_div_iff₀ hρ (by positivity)] at h2'
    rw [hη' rfl]
    change 1 / ρ < Q / (8 * (K₁ + 1 : ℝ)) / (2048 * K)
    rw [← div_mul_eq_div_div, div_lt_div_iff₀ hρ (by positivity)]
    linarith only [h2', mul_le_mul_of_nonneg_left (hK₁.trans hD') hK0.le]
  have hu : 0 < energyScale ρ := energyUnit_pos
  obtain ⟨L₁, hL₁, hprob⟩ := hprob ρ T hρ h1 (by linarith) hT henv
  obtain ⟨L₂, hL₂, hcells⟩ := GridLower.exists_cells hu hK0 (max 100 k₀)
  refine ⟨max L₁ L₂, lt_max_of_lt_left hL₁,
    fun L m n hL hm hn1 hn2 => ?_⟩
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
  obtain ⟨p₂, hfine⟩ := GridLower.exists_fine hT0 n m
  refine ⟨max q₀ (max p₁ p₂), fun P hP => ?_⟩
  obtain ⟨hP0, hP1, hP2⟩ : q₀ ≤ P ∧ p₁ ≤ P ∧ p₂ ≤ P := by simpa only [max_le_iff] using hP
  obtain ⟨hstep1, hfine⟩ := hfine P hP2
  obtain ⟨j', hj', hj, hstep⟩ := GridLower.steps_eq hq₀ hP0
  have hcast : (((2 ^ P - 1 : ℕ) : ℝ) + 1) = 2 ^ P := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    simp
  -- the weights
  obtain ⟨r₀, hr, hr', hrare⟩ := hprob P hP1 hP0 j' hj' hj (ε * s) (by positivity)
  have harm : IsArmScale v k s (1 / T / 2 ^ P) r₀ B ε η m j' := by
    refine GridLower.disk_arms ((le_max_left _ _).trans hk0) hρ hη h2 (by positivity)
      hs0 hK hB hKs hKs' hr hr' ?_ ?_
    · rw [hstep]
      exact hlow
    · rw [hstep, mul_div_assoc]
      exact hup
  have hμ : 0 < ρ * s ^ 3 := by positivity
  obtain ⟨w, hw1, hw2⟩ := hext v k n m j' s (1 / T / 2 ^ P) r₀ (J / (ρ * s ^ 3)) hv harm
    (by positivity) ((div_le_one hμ).2 hJμ)
  have hw : GridLower.IsExtraction v k s (1 / T / (((2 ^ P - 1 : ℕ) : ℝ) + 1)) r₀
      (ν / 2) (J / (ρ * s ^ 3)) q₁ pe m j' n (M * b) K₁ M₁ w := by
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
    hJD.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK0.le) hb0.le), htJ, by rw [hcast]; exact hfine, hj, w, hw, hrare⟩

set_option maxHeartbeats 640000 in
theorem exists_cut {M : ℕ} {pe q R : ℝ} (hM : 1 ≤ M) (hpe : 0 < pe) (hpe1 : pe < 1)
    (hq : 0 < q) (hR : 0 < R) :
    ∃ D ρ₁ : ℝ, 0 < D ∧ 0 < ρ₁ ∧ ∀ b : ℕ, 1 ≤ b → ∀ ρ T, 0 < ρ →
      (b : ℝ) / ρ < ρ₁ → IsLow ρ T → ∀ k₀ : ℕ, ∃ L₁ : ℝ, 0 < L₁ ∧
      ∀ (L : ℝ) (m n : ℕ), L₁ ≤ L → 1 ≤ m → ρ * L ^ 3 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 3 →
        ∃ p₀ : ℕ, ∀ p ≥ p₀,
          GridLower.Available (softCore ρ) ρ L T m (2^p - 1) n M b k₀ pe q R D := by
  let X := |Real.log (q/12)|
  have hX : 0 ≤ X := abs_nonneg _
  obtain ⟨D,ξ,A,a,hD,hξ,hA,ha,h⟩ := calibrated_cut hM hpe hX (by positivity : 0 < q/4/4) hR
  have ht : Filter.Tendsto (fun ρ : ℝ => A * Real.exp (-(a*ρ))) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop ha)).const_mul A
  obtain ⟨d,hd⟩ := Filter.eventually_atTop.mp (ht.eventually_le_const (show 0 < q/4 by positivity))
  refine ⟨D,min ξ (1 / (|d|+1)),hD,by positivity,fun b hb ρ T hρ hρ' hT => ?_⟩
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have ht' : (pe/3)^(M*b) ≤ pe/3 :=
    (pow_le_pow_of_le_one (by positivity) (by linarith) (Nat.mul_pos hM hb)).trans (by rw [pow_one])
  have hm : 3 * Real.exp (-(X*b)) ≤ q/4 := by
    have hs : -(X*b) ≤ Real.log (q/12) := by
      have h1 : -Real.log (q/12) ≤ X := neg_le_abs _
      nlinarith
    have h2 := (Real.le_log_iff_exp_le (by positivity)).mp hs
    linarith
  have hρd : d ≤ ρ := by
    have hx := hρ'.trans_le (min_le_right _ _)
    rw [div_lt_div_iff₀ hρ (by positivity)] at hx
    nlinarith [le_abs_self d,abs_nonneg d]
  exact h b hb pe q hpe hpe1 ht' hm (.inl (by linarith)) ρ T hρ (hρ'.trans_le (min_le_left _ _)) hT (hd ρ hρd)

end Bulk

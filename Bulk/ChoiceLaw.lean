-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.ChoiceErase

/-!
# The law of the mask

The masses of the masks are divided by the total mass, and the constants are chosen.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace Bulk.Choice

open Bulk.Cubic

/-! ### Masses and probabilities -/

section Law

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- A finite family of masses with a positive total mass gives a probability measure. -/
theorem exists_probability {ρ : A → ℝ≥0∞} {W : ℝ≥0∞} (hW : ∑ m, ρ m = W) (h0 : W ≠ 0) (ht : W ≠ ⊤) :
    ∃ μ : Measure A, IsProbabilityMeasure μ ∧
      (∀ (S : Set A) [DecidablePred (· ∈ S)], μ S * W = ∑ m, ρ m * if m ∈ S then 1 else 0) ∧
      ∀ F : A → ℝ, (∀ m, 0 ≤ F m) →
        ENNReal.ofReal (∫ m, F m ∂μ) * W = ∑ m, ρ m * ENNReal.ofReal (F m) := by
  classical
  have h1 : ∑ m, ρ m / W = 1 := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, hW, ENNReal.mul_inv_cancel h0 ht]
  let P := PMF.ofFintype (fun m => ρ m / W) h1
  have h2 : ∀ x : ℝ≥0∞, x / W * W = x := fun x => ENNReal.div_mul_cancel h0 ht
  have h3 : ∀ m, P.toMeasure {m} = ρ m / W := fun m => by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m)]; rfl
  have h4 : ∀ m, ρ m / W ≠ ⊤ := fun m => ENNReal.div_ne_top (ne_top_of_le_ne_top ht
    (hW ▸ Finset.single_le_sum (f := ρ) (fun _ _ => zero_le) (Finset.mem_univ m))) h0
  refine ⟨P.toMeasure, PMF.toMeasure.isProbabilityMeasure P, fun S _ => ?_, fun F hF => ?_⟩
  · rw [PMF.toMeasure_apply_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m ∈ S
    · rw [indicator_of_mem hm, if_pos hm, mul_one]; exact h2 _
    · rw [indicator_of_notMem hm, if_neg hm, mul_zero, zero_mul]
  · have : IsProbabilityMeasure P.toMeasure := PMF.toMeasure.isProbabilityMeasure P
    rw [integral_fintype Integrable.of_finite,
      ENNReal.ofReal_sum_of_nonneg fun m _ => smul_nonneg measureReal_nonneg (hF m), Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_eq_mul, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, h3,
      ENNReal.ofReal_toReal (h4 m), mul_right_comm, h2]

end Law

theorem condVariance_nonneg {N : ℕ} [NeZero N] (M : ℕ) (m : Mask N) : 0 ≤ condVariance M m := by
  unfold condVariance coinMean
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-! ### The constants -/

/-- The bound for the weights of the cells. -/
theorem weight_loss_le {M : ℕ} {η θ : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hθ : 0 ≤ θ)
    (h : 8 * M * η ≤ θ ^ 8) :
    1 - ENNReal.ofReal (1 - η) ^ (8 * M) ≤ ENNReal.ofReal θ ^ 8 := by
  have h1 : 1 - (8 * M : ℕ) * η ≤ (1 - η) ^ (8 * M) := by
    have := one_add_mul_le_pow (a := -η) (by linarith) (8 * M)
    calc _ = 1 + (8 * M : ℕ) * -η := by ring
      _ ≤ _ := this
      _ = _ := by ring
  rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow hθ, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast at h1
  linarith

/-- The sum of the three bounds for the erased edges. -/
theorem erasure_sum_le {M M₁ : ℕ} {lam' τ θ p : ℝ} (hl0 : 0 < lam') (hl1 : lam' ≤ 1) (hτ : 0 ≤ τ)
    (hθ : 0 ≤ θ) (h : 2 ^ M * (1 - lam' / 2) ^ M₁ + (2 * θ + M * (2 * τ)) ≤ p) :
    2 ^ M * ENNReal.ofReal (1 - lam' / 2) ^ M₁ +
      (2 * ENNReal.ofReal θ + M * ENNReal.ofReal (2 * τ)) ≤ ENNReal.ofReal p := by
  have c1 : (2 : ℝ≥0∞) ^ M * ENNReal.ofReal (1 - lam' / 2) ^ M₁ =
      ENNReal.ofReal (2 ^ M * (1 - lam' / 2) ^ M₁) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_ofNat]
  have c2 : (2 : ℝ≥0∞) * ENNReal.ofReal θ = ENNReal.ofReal (2 * θ) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have c3 : (M : ℝ≥0∞) * ENNReal.ofReal (2 * τ) = ENNReal.ofReal (M * (2 * τ)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
  have c4 : 0 ≤ 2 ^ M * (1 - lam' / 2) ^ M₁ :=
    mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  rw [c1, c2, c3, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add c4 (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

section Setup

variable {n N : ℕ} [NeZero N] {M K M₁ : ℕ} {s r₀ ν lam lam' τ η θ p : ℝ}
  {h : Fin (n + 1) → Space → ℝ≥0∞} {a : Fin (n + 1) → Fin 3 → ℤ} {J : Edge N → Finset (Fin (n + 1))}

/-- The three properties of the law of the mask. -/
def IsLaw (M : ℕ) (p s r₀ : ℝ) (a : Fin (n + 1) → Fin 3 → ℤ) (h : Fin (n + 1) → Space → ℝ≥0∞) (J : Edge N → Finset (Fin (n + 1)))
    (μ : Measure (Mask N)) : Prop :=
  (∀ S : Finset (Edge N), (∀ e ∈ S, J e ≠ ∅) → μ.real {m | ∀ e ∈ S, m e = true} ≤ p ^ S.card) ∧
  (∀ (obs : Test M) (g : (Fin (n + 1) → Space) → ℝ), Measurable g → (∀ y (σ : Equiv.Perm (Fin (n + 1)))
    (u : Fin (n + 1) → Fin 3 → ℤ), g (fun i => y (σ i) + period (N * s) (u i)) = g y) →
    ENNReal.ofReal (∫ m, obs.budget m ∂μ) * ∫⁻ y, exclusionDensity (N * s) r₀ h y ≤
      ∫⁻ y, exclusionDensity (N * s) r₀ h y *
        ENNReal.ofReal (obs.pay (obs.score N s (N * s) a y - g y))) ∧
  ∀ (b b' : Vertex N) (z : Space), ENNReal.ofReal (s ^ 3 / 8) ≤ volume (region N s b b' z) →
    ENNReal.ofReal ((∫ m, openScore M m b b' ∂μ) / 32) *
      (n ! * ∫⁻ y, exclusionDensity (N * s) r₀ h y) ≤
    selfOverlap N s b b' z (exclusionDensity (N * s) r₀ h)

/-- Without mass every law with few erased edges is admitted. -/
theorem isLaw_dirac (hp : 0 < p) (hW : ∫⁻ y, exclusionDensity (N * s) r₀ h y = 0) :
    IsLaw M p s r₀ a h J (Measure.dirac fun _ => false) := by
  refine ⟨fun S _ => ?_, fun obs g _ _ => ?_, fun b b' z _ => ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simp
    · have : Measure.real (Measure.dirac fun _ : Edge N => false) {m | ∀ e ∈ S, m e = true} = 0 := by
        rw [measureReal_def, Measure.dirac_apply, indicator_of_notMem]
        · rfl
        · intro hc
          simpa using hc e he
      rw [this]; positivity
  · rw [hW, mul_zero]; exact zero_le
  · rw [hW, mul_zero, mul_zero]; exact zero_le

/-- The law of the mask for given constants. -/
theorem IsSetup.exists_law (H : IsSetup M K M₁ s r₀ ν lam lam' τ η h a J) (hp : 0 < p) (hη : 0 ≤ η)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hMη : 8 * M * η ≤ θ ^ 8)
    (hsum : 2 ^ M * (1 - lam' / 2) ^ M₁ + (2 * θ + M * (2 * τ)) ≤ p) :
    ∃ μ : Measure (Mask N), IsProbabilityMeasure μ ∧ IsLaw M p s r₀ a h J μ := by
  classical
  by_cases hW0 : ∫⁻ y, exclusionDensity (N * s) r₀ h y = 0
  · exact ⟨Measure.dirac fun _ => false, inferInstance, isLaw_dirac hp hW0⟩
  have hWt : ∫⁻ y, exclusionDensity (N * s) r₀ h y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (lintegral_exclusionDensity_le_one _ _ H.data.measurable H.data.finite)
  have G := H.isGood
  obtain ⟨μ, hμ, h1, h2⟩ := exists_probability G.mass hW0 hWt
  refine ⟨μ, hμ, fun S hS => ?_, fun obs g hg hgp => ?_, fun b b' z hz => ?_⟩
  · have e1 := H.sum_erased_le (θ := ENNReal.ofReal θ) (ENNReal.ofReal_le_one.2 hθ1)
      (weight_loss_le hη (H.small.trans (by norm_num)) hθ hMη) S hS
    have e2 := erasure_sum_le H.lam_pos H.lam_one H.tau_nonneg hθ hsum
    have e3 := (le_of_eq (h1 {m | ∀ e ∈ S, m e = true})).trans
      (e1.trans (mul_le_mul_left (pow_le_pow_left' e2 S.card) _))
    have e4 : μ {m | ∀ e ∈ S, m e = true} ≤ ENNReal.ofReal p ^ S.card :=
      (ENNReal.mul_le_mul_iff_left hW0 hWt).1 e3
    rw [← ENNReal.ofReal_pow hp.le] at e4
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) e4
  · rw [h2 _ obs.pos]
    exact G.wind obs g hg hgp
  · refine le_trans (le_of_eq ?_) (G.overlap b b' z hz)
    rw [div_eq_mul_one_div, mul_comm _ (1 / 32 : ℝ), ENNReal.ofReal_mul (by norm_num), mul_assoc]
    congr 1
    rw [mul_left_comm]
    congr 1
    exact h2 _ fun m => openScore_nonneg M m b b'

/-- The assumptions hold for a small ratio `r₀/s`. -/
theorem isSetup_of_small (hD : IsChoiceData N K M₁ s r₀ (τ / (16 * M)) lam h a J) (hN : 4 ≤ N)
    (hM : 1 ≤ M) (hs : 0 < s) (hr : 0 < r₀) (hl0 : 0 < lam') (hl : lam' ≤ lam) (hl1 : lam' ≤ 1)
    (hτ : 0 < τ) (hη : η = 2 * τ) (hη1 : η ≤ 1 / 32) (hrs : r₀ ≤ τ / (64 * (K + 1)) * s) :
    IsSetup M K M₁ s r₀ (τ / (16 * M)) lam lam' τ η h a J := by
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  set ε : ℝ := τ / (64 * (K + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεK : ε * (64 * (K + 1)) = τ := by rw [hε]; field_simp
  have hε1 : 64 * ε ≤ τ := by nlinarith
  have hs2 : 0 < s ^ 3 := by positivity
  have hrs' : r₀ * s ^ 2 ≤ ε * s ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hrs (sq_nonneg s)]
  have hr1 : r₀ ≤ s := by nlinarith
  have hr2 : r₀ ^ 3 ≤ ε * s ^ 3 := by
    rw [pow_succ',pow_succ' s]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr1 2) hr.le).trans (by nlinarith)
  exact
    { data := hD
      four_le := hN
      one_le := hM
      side := hs
      range := hr
      range_le := by nlinarith
      nu_nonneg := by positivity
      lam_pos := hl0
      lam_le := hl
      lam_one := hl1
      loss := by
        have e1 : 8 * (M : ℝ) * (τ / (16 * M) * s ^ 3) = τ / 2 * s ^ 3 := by field_simp; ring
        rw [e1]
        nlinarith [mul_le_mul_of_nonneg_right hε1 hs2.le]
      total := by
        have e1 : (K : ℝ) * (64 * r₀ ^ 3) ≤ K * (64 * (ε * s ^ 3)) := by gcongr
        have e2 : (K : ℝ) * (64 * ε) ≤ τ := by nlinarith
        have e4 : (K : ℝ) * (64 * ε) * s ^ 3 ≤ τ * s ^ 3 := by gcongr
        rw [hη]
        linarith
      small := hη1 }

end Setup

theorem one_batch {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) :
    ∃ d : ℕ, 1 ≤ d ∧ (1 - min lam 1 / 2) ^ d < p / 6 := by
  have h := lt_min hlam one_pos
  have h1 : min lam 1 ≤ 1 := min_le_right _ _
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (show 0 < p / 6 by positivity)
    (show 1 - min lam 1 / 2 < 1 by linarith)
  exact ⟨d + 1, Nat.succ_pos _, lt_of_le_of_lt
    (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ d)) hd⟩

/-- Fixed number of candidates per coin, independent of the number of coins. -/
def trials (p lam : ℝ) : ℕ :=
  if h : 0 < p ∧ 0 < lam then (one_batch h.1 h.2).choose else 1

theorem trials_spec {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) :
    1 ≤ trials p lam ∧ (1 - min lam 1 / 2) ^ trials p lam < p / 6 := by
  rw [trials, dif_pos (And.intro hp hlam)]
  exact (one_batch hp hlam).choose_spec

/-- The choice lemma with the region and the folded density of this folder. -/
theorem exists_law (M : ℕ) (hM : 1 ≤ M) (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (r : ℝ) (hr₀ : 0 < r) (htr : (r/3)^M ≤ p/3) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ lam : ℝ, 0 < lam → ∃ M₁ : ℕ, 1 ≤ M₁ ∧ M₁ = trials r lam * M ∧ ∀ K : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ (N n : ℕ) [NeZero N] (s r₀ : ℝ) (h : Fin (n + 1) → Space → ℝ≥0∞)
        (a : Fin (n + 1) → Fin 3 → ℤ) (J : Edge N → Finset (Fin (n + 1))), 4 ≤ N → 0 < s → 0 < r₀ →
        r₀ ≤ ε * s → IsChoiceData N K M₁ s r₀ ν lam h a J →
          ∃ μ : Measure (Mask N), IsProbabilityMeasure μ ∧ IsLaw M p s r₀ a h J μ := by
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  set θ : ℝ := p / 6 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 6 := by rw [hθ]; linarith
  have hθ4 : θ ^ 8 ≤ θ / 6 ^ 3 := by
    calc θ ^ 8 ≤ θ ^ 4 := pow_le_pow_of_le_one hθ0.le (by linarith) (by decide)
      _ = θ * θ ^ 3 := by ring
      _ ≤ θ * (1 / 6) ^ 3 := by gcongr
      _ = _ := by ring
  set τ : ℝ := θ ^ 8 / (16 * M) with hτ
  have hτ0 : 0 < τ := by positivity
  have hMτ : 16 * M * τ = θ ^ 8 := by rw [hτ]; field_simp
  have hτ1 : 2 * τ ≤ 1 / 32 := by nlinarith
  refine ⟨τ / (16 * M), by positivity, fun lam hlam => ?_⟩
  have hl0 : 0 < min lam 1 := lt_min hlam one_pos
  have hl1 : min lam 1 ≤ 1 := min_le_right _ _
  obtain ⟨h1,h2⟩ := trials_spec hr₀ hlam
  let M₁ := trials r lam * M
  have hM₁1 : 1 ≤ M₁ := Nat.mul_pos h1 hM
  refine ⟨M₁, hM₁1, rfl, fun K => ⟨τ / (64 * (K + 1)), by positivity,
    fun N n _ s r₀ h a J hN hs hr hrs hD => ?_⟩⟩
  have H := isSetup_of_small (η := 2 * τ) hD hN hM hs hr hl0 (min_le_left _ _) hl1 hτ0 rfl hτ1 hrs
  refine H.exists_law hp (by positivity) hθ0.le (by linarith) (by linarith) ?_
  have d1 : 2 ^ M * (1 - min lam 1 / 2) ^ M₁ ≤ p / 3 := by
    unfold M₁
    rw [pow_mul, ← mul_pow]
    have hb : 0 ≤ 2 * (1 - min lam 1 / 2) ^ trials r lam :=
      mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)
    have hb' : 2 * (1 - min lam 1 / 2) ^ trials r lam ≤ r / 3 := by linarith
    exact (pow_le_pow_left₀ hb hb' M).trans htr
  have d2 : M * (2 * τ) = θ ^ 8 / 8 := by rw [← hMτ]; ring
  rw [d2]
  linarith

end Bulk.Choice

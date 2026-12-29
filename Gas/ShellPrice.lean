-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Adapted from Planar/Shells.lean for a uniform quadratic bound on the loss.
module

public import Gas.Quadratic

/-! # Summing the quadratic shell costs -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar.Shells.Data

variable {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
variable {Y H : ℕ → (ι → ℝ) → ℝ} {S T : ℕ → Set ι} {δ : ℝ}

lemma rare_ratio (D : Data ν Y H S T δ) (hd : 0 ≤ δ) (hs : δ ≤ 1/1024)
    (j n : ℕ) {x : ℝ} (hx : 1 ≤ 2 ^ (j+n) * x) :
    ‖∫ ω, lower Y H j ω * rare Y H j ω * block Y (j + 1) n ω ∂(Measure.pi ν)‖ ≤
      4096 * δ^2 * (1/4)^n * x := by
  refine (D.rare_small hd hs j n).trans ?_
  have hp : (1/4:ℝ)^j ≤ (1/2:ℝ)^j := by gcongr; norm_num
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4096*δ^2)) (by positivity : 0 ≤ (1/8:ℝ)^n)).trans ?_
  refine (le_mul_of_one_le_right (by positivity) hx).trans_eq ?_
  rw [pow_add]
  have he : (1/2:ℝ)^j*2^j = 1 := by rw [← mul_pow]; norm_num
  have hf : (1/8:ℝ)^n*2^n = (1/4:ℝ)^n := by rw [← mul_pow]; norm_num
  linear_combination (4096*δ^2*(1/8)^n*2^n*x) * he + (4096*δ^2*x) * hf

lemma quadratic_expansion (D : Data ν Y H S T δ) (hδ : 0 ≤ δ) (hs : δ ≤ 1/1024) {z : ℕ → ℝ}
    (hz : ∀ k, ∫ ω, lower Y H k ω ∂(Measure.pi ν) = (z k : ℂ)) {m : ℕ}
    (hpos : ∀ k ≤ m, 0 ≤ z k) (hdec : ∀ k ≤ m, z k ≤ 2 ^ (m - k) * z m)
    (hlow : 1 ≤ 2 ^ m * z m) (j : ℕ) : ∀ n, 1 ≤ n → j + n = m + 1 →
    ‖∫ ω, lower Y H j ω * block Y j n ω ∂(Measure.pi ν)‖ ≤ 32768 * δ^2 * (1/2)^n * z m := by
  have hzm := hpos m le_rfl
  have hb (j n : ℕ) (hp : 1 ≤ n) :
      ‖∫ ω, block Y j n ω ∂Measure.pi ν‖ * 2 ^ (n-1) ≤ 4096 * δ^2 * (1/4)^n := by
    refine (mul_le_mul (D.block_small hδ hs j n hp)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le n 1))
      (by positivity) (by positivity)).trans_eq ?_
    rw [mul_assoc,← mul_pow]
    norm_num
  induction j with
  | zero =>
    intro n hp hn
    obtain rfl : n = m+1 := by omega
    simp only [lower, Finset.range_zero, Finset.prod_empty, one_mul]
    refine (le_mul_of_one_le_right (norm_nonneg _) hlow).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hb 0 (m+1) hp).trans (by
      gcongr <;> norm_num)) hzm
  | succ j ih =>
    intro n hp hn
    obtain rfl : m = j+n := by omega
    have h₂ := ih (n + 1) (by omega) (by omega)
    have h₃ := D.rare_ratio hδ hs j n hlow
    have h₁ : ‖(z j : ℂ) * ∫ ω, block Y (j+1) n ω ∂(Measure.pi ν)‖ ≤
        8192 * δ^2 * (1/4)^n * z (j+n) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos j (by omega))]
      have hl := mul_le_mul (hdec j (by omega)) (D.block_small hδ hs (j+1) n hp)
        (norm_nonneg _) (by positivity)
      rw [Nat.add_sub_cancel_left] at hl
      refine hl.trans ?_
      have he : (1/8:ℝ)^n * 2^n = (1/4:ℝ)^n := by rw [← mul_pow]; norm_num
      have h0 : 0 ≤ δ^2 * (1/4)^n * z (j+n) := by positivity
      linarith [congrArg (fun x => x * (δ^2 * z (j+n))) he]
    rw [D.integral_lower_succ, hz]
    refine (norm_add₃_le).trans ((add_le_add (add_le_add h₁ h₂) h₃).trans ?_)
    have h' : δ^2 * (1/4)^n * z (j+n) ≤ δ^2 * (1/2)^n * z (j+n) := by gcongr; norm_num
    rw [pow_succ (1/2:ℝ) n]
    linarith [show 0 ≤ δ^2 * (1/2)^n * z (j+n) by positivity]

lemma quadratic_step (D : Data ν Y H S T δ) (hδ : 0 ≤ δ) (hs : δ ≤ 1/1024) {z : ℕ → ℝ}
    (hz : ∀ k, ∫ ω, lower Y H k ω ∂(Measure.pi ν) = (z k : ℂ)) {m : ℕ}
    (hpos : ∀ k ≤ m, 0 ≤ z k) (hdec : ∀ k ≤ m, z k ≤ 2 ^ (m - k) * z m)
    (hlow : 1 ≤ 2 ^ m * z m) : (1 - 131072 * δ^2) * z m ≤ z (m + 1) := by
  have h₂ := D.quadratic_expansion hδ hs hz hpos hdec hlow m 1 le_rfl rfl
  have h₃ := D.rare_ratio hδ hs m 0 hlow
  have e := D.integral_lower_succ m 0
  have b0 : ∀ ω, block Y (m + 1) 0 ω = 1 := fun ω => by simp [block]
  simp only [b0, mul_one, zero_add, integral_const, probReal_univ, one_smul, hz] at e h₃
  have e' : ((z (m + 1) - z m : ℝ) : ℂ) =
      ∫ ω, lower Y H m ω * block Y m 1 ω ∂(Measure.pi ν) +
      ∫ ω, lower Y H m ω * rare Y H m ω ∂(Measure.pi ν) := by
    push_cast
    rw [e]
    ring
  have h₄ : |z (m + 1) - z m| ≤ 32768 * δ^2 * (1/2)^1 * z m + 4096 * δ^2 * (1/4)^0 * z m := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e']
    exact (norm_add_le _ _).trans (add_le_add h₂ h₃)
  have h₅ := (abs_le.1 h₄).1
  rw [pow_one, pow_zero] at h₅
  linarith [mul_nonneg (sq_nonneg δ) (hpos m le_rfl)]

/-- The induction over the number of factors. -/
lemma quadratic_pow (D : Data ν Y H S T δ) (hδ : 0 ≤ δ) {t : ℝ} (hs : δ ≤ 1/1024) (ht : 1 / 2 ≤ t) (htr : t ≤ 1 - 131072 * δ^2) {z : ℕ → ℝ}
    (hz : ∀ k, ∫ ω, lower Y H k ω ∂(Measure.pi ν) = (z k : ℂ)) (m : ℕ) :
    t ^ m ≤ z m ∧ ∀ k ≤ m, 0 ≤ z k ∧ z k ≤ 2 ^ (m - k) * z m := by
  have h0 : z 0 = 1 := by
    have := hz 0
    simp only [lower, Finset.range_zero, Finset.prod_empty, integral_const, probReal_univ,
      one_smul] at this
    exact_mod_cast this.symm
  induction m with
  | zero =>
    refine ⟨by rw [h0, pow_zero], fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    simp [h0]
  | succ m ih =>
    obtain ⟨h₁, h₂⟩ := ih
    have hlow : 1 ≤ 2 ^ m * z m := by simpa [h0] using (h₂ 0 (Nat.zero_le _)).2
    have hzm := (h₂ m le_rfl).1
    have h₃ := (mul_le_mul_of_nonneg_right htr hzm).trans
      (D.quadratic_step hδ hs hz (fun k hk => (h₂ k hk).1) (fun k hk => (h₂ k hk).2) hlow)
    have h₄ : z m ≤ 2 * z (m + 1) := by nlinarith
    refine ⟨?_, fun k hk => ?_⟩
    · rw [pow_succ, mul_comm]
      exact (mul_le_mul_of_nonneg_left h₁ (by linarith)).trans h₃
    · rcases Nat.lt_or_ge m k with hk' | hk'
      · obtain rfl : k = m + 1 := by omega
        rw [Nat.sub_self, pow_zero, one_mul]
        exact ⟨by linarith, le_rfl⟩
      · refine ⟨(h₂ k hk').1, (h₂ k hk').2.trans ?_⟩
        rw [Nat.succ_sub hk', pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left h₄ (by positivity)

end BoseGas2D.Planar.Shells.Data

namespace BoseGas2D.Planar

theorem quadratic_product {δ t : ℝ} (hδ : 0 < δ) (hs : δ ≤ 1/1024)
    (ht : 1/2 ≤ t) (ht1 : t ≤ 1 - 131072*δ^2) :
    ∀ (ι : Type) [Fintype ι] (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, (ν i).map (fun s => -s) = ν i) →
      ∀ (Y H : ℕ → (ι → ℝ) → ℝ) (S T : ℕ → Set ι),
      (∀ j, Measurable (Y j)) → (∀ j, Measurable (H j)) →
      (∀ j ω, Y j (-ω) = -Y j ω) → (∀ j ω, H j (-ω) = -H j ω) →
      (∀ j, DependsOn (Y j) (S j)) → (∀ j, DependsOn (H j) (T j)) →
      (∀ i j, i + 2 ≤ j → Disjoint (S j) (S i ∪ T i)) →
      (∀ j, Integrable (fun ω => Y j ω ^ 2) (Measure.pi ν)) →
      (∀ j, ∫ ω, Y j ω ^ 2 ∂(Measure.pi ν) ≤ δ ^ 2) →
      (∀ j, (Measure.pi ν).real {ω | H j ω ≠ 0} ≤ δ ^ 2 * (1 / 16) ^ j) →
      ∀ M : ℕ, ∃ z : ℝ, t ^ M ≤ z ∧
        ∫ ω, Complex.exp (2 * Real.pi * Complex.I *
          ((∑ j ∈ Finset.range M, (Y j ω + H j ω) : ℝ) : ℂ)) ∂(Measure.pi ν) = z := by
  intro ι _ ν _ symm Y H S T measY measH oddY oddH depY depH gap intY varY rareH M
  have D : Shells.Data ν Y H S T δ :=
    ⟨symm, measY, measH, oddY, oddH, depY, depH, gap, intY, varY, rareH⟩
  refine ⟨(∫ ω, Shells.lower Y H M ω ∂(Measure.pi ν)).re, ?_, ?_⟩
  · exact (D.quadratic_pow hδ.le hs ht ht1
      (z := fun k => (∫ ω, Shells.lower Y H k ω ∂(Measure.pi ν)).re) D.integral_lower M).1
  · simp only [Shells.exp_sum_eq_lower]
    exact D.integral_lower M

end BoseGas2D.Planar

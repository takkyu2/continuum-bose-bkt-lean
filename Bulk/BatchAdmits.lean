-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified to allow a fixed loss in volume in place of a bound linear in radius.
module

public import Bulk.ChoiceLaw

/-! # A single batch with a cubic bound on deleted volume -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Choice

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

open Bulk.Cubic

def Admits (M K M₁ : ℕ) (s r₀ ν lam p : ℝ) (N : ℕ) [NeZero N] :=
  ∀ (n : ℕ) (h : Fin (n + 1) → Space → ℝ≥0∞)
    (a : Fin (n + 1) → Fin 3 → ℤ) (J : Edge N → Finset (Fin (n + 1))),
      IsChoiceData N K M₁ s r₀ (2*ν) lam h a J →
        ∃ μ : Measure (Mask N), IsProbabilityMeasure μ ∧ IsLaw M p s r₀ a h J μ

theorem admits (M : ℕ) (hM : 1 ≤ M) (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (r : ℝ) (hr₀ : 0 < r) (htr : (r/3)^M ≤ p/3) :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ 1 ∧ ∀ lam : ℝ, 0 < lam →
      ∃ M₁ : ℕ, 1 ≤ M₁ ∧ M₁ = trials r lam * M ∧ ∀ (N K : ℕ) [NeZero N] (s r₀ : ℝ),
      4 ≤ N → 0 < s → 0 < r₀ → r₀ ≤ ν * s → K * (64 * r₀ ^ 3) ≤ ν * s ^ 3 →
        Admits M K M₁ s r₀ ν lam p N := by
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
  let ν := τ / (32 * M)
  have hν0 : 0 < ν := by unfold ν;positivity
  have hν : 32 * ν ≤ τ := by
    dsimp only [ν]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨ν,hν0,by linarith, fun lam hlam => ?_⟩
  have hl0 : 0 < min lam 1 := lt_min hlam one_pos
  have hl1 : min lam 1 ≤ 1 := min_le_right _ _
  obtain ⟨h1,h2⟩ := trials_spec hr₀ hlam
  let M₁ := trials r lam * M
  have hM₁1 : 1 ≤ M₁ := Nat.mul_pos h1 hM
  refine ⟨M₁,hM₁1,rfl,fun N K _ s r₀ hN hs hr hrs hk n h a J hD => ?_⟩
  have hνs : 32 * (ν * s ^ 3) ≤ τ * s ^ 3 := by
    rw [← mul_assoc]; gcongr
  have H : IsSetup M K M₁ s r₀ (2*ν) lam (min lam 1) τ (2*τ) h a J := by
    refine ⟨hD,hN,hM,hs,hr,?_,by positivity,hl0,min_le_left _ _,hl1,?_,?_,hτ1⟩
    · have hle : 2 * ν ≤ 1 := by linarith
      nlinarith
    · have e : 8 * (M : ℝ) * (2 * ν * s ^ 3) = τ / 2 * s ^ 3 := by
        unfold ν;field_simp;ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right hrs (sq_nonneg s)]
    · nlinarith [show 0 < ν * s ^ 3 by positivity]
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

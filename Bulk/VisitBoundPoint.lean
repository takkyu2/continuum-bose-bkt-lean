-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.ArmDefs
import Bulk.UnfoldHeat
public import Bulk.Burst

/-!
# The weight of one visiting path

A path of the diameter bin `i` that visits the neighbourhood of a box of `U` carries a weight
`exp(lam N)`. The end points `x`, `x'` of the bridge are at the box distance `M` from `U`. Both
`exp(lam N)` and `exp(2 κ₂ M²)` are paid for with a small part of the exponents `g` and `κ₁ i²` and with a
widening of the Gaussians at the two ends.
-/

public section

open MeasureTheory Set
open scoped ENNReal


namespace Bulk.VisitBound

theorem lam_count_le {A i N lam g κ κ₁ t : ℝ} (ha : 0 ≤ A) (hlam : 0 ≤ lam) (hg : 0 ≤ g) (hκ : 0 ≤ κ)
    (hN : N ≤ 2 * (2 * A + 3) ^ 3 * (1 + (i + 1) ^ 2 * t))
    (h1 : lam ≤ κ * g) (h2 : lam * t ≤ κ)
    (h3 : 16 * (2 * A + 3) ^ 3 * κ ≤ 1) (h4 : 256 * (2 * A + 3) ^ 3 * κ ≤ κ₁) :
    lam * N ≤ g / 8 + κ₁ * i ^ 2 / 16 + 16 := by
  set W := (2 * A + 3) ^ 3
  have hw : 0 ≤ W := by positivity
  have e2 : lam * (2 * W) ≤ g / 8 := by
    nlinarith [mul_le_mul_of_nonneg_right h3 hg, mul_le_mul_of_nonneg_right h1 hw]
  have e3 : 2 * W * ((i + 1) ^ 2 * (lam * t)) ≤ 2 * W * ((i + 1) ^ 2 * κ) := by gcongr
  have e4 : 2 * W * ((i + 1) ^ 2 * κ) ≤ 4 * W * κ * (i ^ 2 + 1) := by
    nlinarith [mul_nonneg (mul_nonneg hw hκ) (sq_nonneg (i-1))]
  have e5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg i)
  have e6 := mul_le_mul_of_nonneg_left hN hlam
  nlinarith [mul_nonneg (mul_nonneg hw hκ) (sq_nonneg i)]

theorem colour_le {A i M κ₁ κ₂ t p₁ p₂ q₁ q₂ D : ℝ} (hM0 : 0 ≤ M) (hκ₂ : 0 ≤ κ₂)
    (hM : M ≤ A + 1 + D + p₁ + p₂) (hD : D ^ 2 = (i + 1) ^ 2 * t) (ht : t ≤ 2)
    (h1 : p₁ ^ 2 ≤ 32 * q₁) (h2 : p₂ ^ 2 ≤ 32 * q₂) (h3 : 256 * κ₂ ≤ 1) (h4 : 512 * κ₂ ≤ κ₁) :
    2 * κ₂ * M ^ 2 ≤ κ₁ * i ^ 2 / 16 + ((A + 1) ^ 2 + 1) + q₁ + q₂ := by
  have e1 : M ^ 2 ≤ 4 * ((A + 1) ^ 2 + D ^ 2 + p₁ ^ 2 + p₂ ^ 2) := by
    refine (pow_le_pow_left₀ hM0 hM 2).trans ?_
    nlinarith [sq_nonneg (A + 1 - D), sq_nonneg (A + 1 - p₁), sq_nonneg (A + 1 - p₂),
      sq_nonneg (D - p₁), sq_nonneg (D - p₂), sq_nonneg (p₁ - p₂)]
  have e2 : D ^ 2 ≤ 4 * i ^ 2 + 4 := by
    rw [hD]
    calc _ ≤ (i + 1) ^ 2 * 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (i - 1)]
  have hq₁ : 0 ≤ q₁ := by nlinarith [sq_nonneg p₁]
  have hq₂ : 0 ≤ q₂ := by nlinarith [sq_nonneg p₂]
  have e3 : 2 * κ₂ * M ^ 2 ≤
      2 * κ₂ * (4 * ((A + 1) ^ 2 + (4 * i ^ 2 + 4) + 32 * q₁ + 32 * q₂)) := by
    gcongr
    linarith
  have e4 : 256 * κ₂ * ((A + 1) ^ 2 + 1 + q₁ + q₂) ≤ 1 * ((A + 1) ^ 2 + 1 + q₁ + q₂) := by
    gcongr
  have e5 : 512 * κ₂ * i ^ 2 ≤ κ₁ * i ^ 2 := by gcongr
  nlinarith [mul_nonneg hκ₂ (sq_nonneg (A + 1))]

/-- The square of a displacement in units of the side `s`, for a Gaussian of time `σ ≤ 4 s²`. -/
theorem sq_div_side_le {s σ e : ℝ} (hs : 0 < s) (hσ : 0 < σ) (h : σ ≤ 4 * s ^ 2) :
    (e / s) ^ 2 ≤ 32 * (e ^ 2 / (8 * σ)) := by
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h1 : 32 * (e ^ 2 / (8 * σ)) * s ^ 2 = e ^ 2 * (4 * s ^ 2 / σ) := by field_simp; ring
  rw [h1]
  exact le_mul_of_one_le_right (sq_nonneg e) ((one_le_div hσ).2 h)

open Classical in
/-- **The weight of one path.** -/
theorem weight_le {L g lam κ κ₁ κ₂ σ₁ σ₂ δ : ℝ} {A k r M i : ℕ} [NeZero k]
    {U : Finset (Fin 3 → ZMod k)} {x x' : Space} {w : Fin (r + 1) → Space} (hL : 0 < L)
    (hM : ∀ n, boxOf L k x ∈ boxNear n U → boxOf L k x' ∈ boxNear n U → M ≤ n)
    (hcover : w ∉ excessive (L/k) δ ((i:ℝ)+1) r)
    (hd : ∀ j j', ‖w j - w j'‖ ≤ (i + 1) * √δ) (hvis : ∃ c ∈ U, Visits L A c w)
    (hδ : 0 < δ) (hδs : δ ≤ 2 * (L / k) ^ 2) (hσ₁ : 0 < σ₁) (hσ₁s : σ₁ ≤ 4 * (L / k) ^ 2)
    (hσ₂ : 0 < σ₂) (hσ₂s : σ₂ ≤ 4 * (L / k) ^ 2) (hg : 0 ≤ g) (hlam : 0 ≤ lam)
    (hlamg : lam ≤ κ * g) (hlamδ : lam * δ ≤ κ * (L / k) ^ 2)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκA : 16 * (2 * (A : ℝ) + 3) ^ 3 * κ ≤ 1) (hκκ₁ : 256 * (2 * (A : ℝ) + 3) ^ 3 * κ ≤ κ₁)
    (hκ₂ : 0 ≤ κ₂) (hκ₂1 : 256 * κ₂ ≤ 1) (hκ₂κ₁ : 512 * κ₂ ≤ κ₁) :
    Real.exp (lam * ((U.filter fun c => Visits L A c w).card : ℝ)) *
        (heat σ₁ (w 0 - x) * heat σ₂ (x' - w (Fin.last r))) ≤
      Real.exp (-2 * (g / 16 + κ₂ * (M : ℝ) ^ 2)) *
        (16 * Real.exp (g / 4 + κ₁ * (i : ℝ) ^ 2 / 8 + (((A : ℝ) + 1) ^ 2 + 17))) *
          (heat (2 * σ₁) (w 0 - x) * heat (2 * σ₂) (x' - w (Fin.last r))) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hs : 0 < L / k := div_pos hL hk
  set s := L / k with hsdef
  set N : ℝ := ((U.filter fun c => Visits L A c w).card : ℝ)
  set e₁ := ‖w 0 - x‖
  set e₂ := ‖x' - w (Fin.last r)‖
  set d := (i + 1 : ℝ) * √δ
  have he₁ : 0 ≤ e₁ := norm_nonneg _
  have he₂ : 0 ≤ e₂ := norm_nonneg _
  have hd0 : 0 ≤ d := by positivity
  have hD : (d / s) ^ 2 = ((i : ℝ) + 1) ^ 2 * (δ / s ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hδ.le, mul_div_assoc]
  have hN : N ≤ 2 * (2 * (A:ℝ) + 3) ^ 3 * (1 + ((i:ℝ)+1)^2 * (δ/s^2)) :=
    card_visits_le hL A U hδ hcover
  have h1 : lam * N ≤ g / 8 + κ₁ * (i : ℝ) ^ 2 / 16 + 16 := by
    refine lam_count_le (Nat.cast_nonneg A) hlam hg hκ hN hlamg ?_ hκA hκκ₁
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact hlamδ
  have hMle : (M : ℝ) ≤ A + 1 + d / s + e₁ / s + e₂ / s := by
    obtain ⟨c, hc, hcw⟩ := hvis
    have h2 : M ≤ A + ⌈((e₁ + e₂) + d) / s⌉₊ := by
      refine hM _ (boxOf_mem_of_visits hL hc hcw hd (i := 0) ?_)
        (boxOf_mem_of_visits hL hc hcw hd (i := Fin.last r) ?_)
      · rw [norm_sub_rev]; linarith
      · linarith
    have h3 : (M : ℝ) ≤ A + (⌈((e₁ + e₂) + d) / s⌉₊ : ℝ) := by exact_mod_cast h2
    have h4 := Nat.ceil_lt_add_one (a := ((e₁ + e₂) + d) / s) (by positivity)
    rw [add_div, add_div] at h4 h3
    linarith
  have h2 := colour_le (κ₁ := κ₁) (Nat.cast_nonneg M) hκ₂ hMle hD
    ((div_le_iff₀ (by positivity)).2 hδs) (sq_div_side_le hs hσ₁ hσ₁s)
    (sq_div_side_le hs hσ₂ hσ₂s) hκ₂1 hκ₂κ₁
  have hh₁ : 0 ≤ heat σ₁ (w 0 - x) := Unfold.heat_nonneg hσ₁ _
  have hh₂ : 0 ≤ heat σ₂ (x' - w (Fin.last r)) := Unfold.heat_nonneg hσ₂ _
  have h3 : Real.exp (lam * N) ≤ Real.exp (-2 * (g / 16 + κ₂ * (M : ℝ) ^ 2)) *
      Real.exp (g / 4 + κ₁ * (i : ℝ) ^ 2 / 8 + (((A : ℝ) + 1) ^ 2 + 17)) *
        (Real.exp (e₁ ^ 2 / (8 * σ₁)) * Real.exp (e₂ ^ 2 / (8 * σ₂))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith
  calc _ ≤ (Real.exp (-2 * (g / 16 + κ₂ * (M : ℝ) ^ 2)) *
        Real.exp (g / 4 + κ₁ * (i : ℝ) ^ 2 / 8 + (((A : ℝ) + 1) ^ 2 + 17)) *
          (Real.exp (e₁ ^ 2 / (8 * σ₁)) * Real.exp (e₂ ^ 2 / (8 * σ₂)))) *
            (heat σ₁ (w 0 - x) * heat σ₂ (x' - w (Fin.last r))) := by gcongr
    _ = Real.exp (-2 * (g / 16 + κ₂ * (M : ℝ) ^ 2)) *
        Real.exp (g / 4 + κ₁ * (i : ℝ) ^ 2 / 8 + (((A : ℝ) + 1) ^ 2 + 17)) *
          ((heat σ₁ (w 0 - x) * Real.exp (e₁ ^ 2 / (8 * σ₁))) *
            (heat σ₂ (x' - w (Fin.last r)) * Real.exp (e₂ ^ 2 / (8 * σ₂)))) := by ring
    _ ≤ _ := by
      have e1 := FreePaths.heat_wider hσ₁ (w 0 - x)
      have e2 := FreePaths.heat_wider hσ₂ (x' - w (Fin.last r))
      have h0 := Unfold.heat_nonneg (by positivity : 0 < 2 * σ₁) (w 0 - x)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul e1 e2 (by positivity) (by positivity))
        (show 0 ≤ Real.exp (-2 * (g / 16 + κ₂ * (M : ℝ) ^ 2)) *
        Real.exp (g / 4 + κ₁ * (i : ℝ) ^ 2 / 8 + (((A : ℝ) + 1) ^ 2 + 17)) by positivity)).trans_eq
        (by ring)

end Bulk.VisitBound

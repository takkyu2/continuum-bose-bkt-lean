-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.LocalRequirement
public import Bulk.ArmDefs
public import Bulk.Profile
import Bulk.ReserveStrong

/-!
# Many strongly good legs in good surroundings

Lemma 7.4, the deterministic part.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal


namespace Bulk

variable [ThermalWindow]

open Classical in
/-- Good surroundings of the box `x`. At the three cuts every box nearby contains between `c μ` and `C μ`
points, `μ = ρ s³`, and at most `a₀ μ` points with another point within `ζ`. At most `a₀ μ` arms on
each side are long and visit the neighbourhood of `x`. -/
structure IsGoodEnvironment (ρ L ζ c C a₀ D h : ℝ) {k : ℕ} [NeZero k] {n j' : ℕ}
    (P Q : Fin n → Fin (j' + 1) → Space) (b : Fin n → Space) (x : Fin 3 → ZMod k) : Prop where
  counts : ∀ X ∈ ({fun i => P i 0, fun i => Q i 0, b} : Set (Fin n → Space)), ∀ y ∈ boxNear 200 {x},
    c * (ρ * (L / k) ^ 3) ≤ (Finset.univ.filter fun i => boxOf L k (X i) = y).card ∧
    (Finset.univ.filter fun i => boxOf L k (X i) = y).card ≤ C * (ρ * (L / k) ^ 3) ∧
    (Finset.univ.filter fun i => boxOf L k (X i) = y ∧
      ∃ i', i' ≠ i ∧ torusNorm L (X i - X i') ≤ ζ).card ≤ a₀ * (ρ * (L / k) ^ 3)
  long_first : (Finset.univ.filter fun i => IsLong (D * √((j' + 1) * h)) (withEnd (P i) (Q i 0)) ∧
    Visits L 150 x (withEnd (P i) (Q i 0))).card ≤ a₀ * (ρ * (L / k) ^ 3)
  long_second : (Finset.univ.filter fun i => IsLong (D * √((j' + 1) * h)) (withEnd (Q i) (b i)) ∧
    Visits L 150 x (withEnd (Q i) (b i))).card ≤ a₀ * (ρ * (L / k) ^ 3)
namespace Reserve

section Environment

variable {v : Space → ℝ≥0∞} {ρ ε L h c₀ C₀ R C₁ e ζ c C D K η ν : ℝ} {k n j' : ℕ} [NeZero k]
  {P Q : Fin n → Fin (j' + 1) → Space} {b : Fin n → Space} {x : Fin 3 → ZMod k}

open Classical in
/-- The number of candidates in good surroundings. -/
private theorem half_le_card_candidates (hρ : 0 < ρ) (hL : 0 < L) (hc : 0 < c) (hD : 0 < D)
    (hshort : D * √((j' + 1) * h) ≤ L / k / 4)
    (hE : IsGoodEnvironment ρ L ζ c C (c / 200) D h P Q b x) :
    c / 2 * (ρ * (L / k) ^ 3) ≤ (Finset.univ.filter fun i =>
      IsCandidate L (ζ) (D * √((j' + 1) * h)) P Q b x i).card := by
  have hs : 0 < L / k := div_pos hL (by exact_mod_cast NeZero.pos k)
  have hμ0 : 0 < c * (ρ * (L / k) ^ 3) := by positivity
  have h1 := card_candidates_ge hL P Q b x (d := D * √((j' + 1) * h))
    (A := c / 200 * (ρ * (L / k) ^ 3)) (r := ζ) (by linarith) (by positivity) (by positivity)
    (fun X hX y hy => (hE.counts X hX y hy).2.2) hE.long_first hE.long_second
  have h2 := (hE.counts (fun i => P i 0) (by simp) x (self_mem_boxNear 200 x)).1
  linarith

/-- The number of visitors in good surroundings. -/
private theorem visitorCount_le (hρ : 0 < ρ) (hL : 0 < L) (hc : 0 < c) (hC : 0 < C)
    (hshort : D * √((j' + 1) * h) ≤ L / k / 4)
    (hE : IsGoodEnvironment ρ L ζ c C (c / 200) D h P Q b x) :
    (visitorCount L P Q b x : ℝ) ≤ 2 * (27818127 * C + c) * (ρ * (L / k) ^ 3) := by
  have hs : 0 < L / k := div_pos hL (by exact_mod_cast NeZero.pos k)
  have hμ0 : 0 < c * (ρ * (L / k) ^ 3) := by positivity
  have hM : 0 ≤ C * (ρ * (L / k) ^ 3) := by positivity
  have h1 := card_visitors_le hL P (fun i => Q i 0) x (d := D * √((j' + 1) * h)) (by linarith) hM
    (fun y hy => (hE.counts (fun i => P i 0) (by simp) y hy).2.1) hE.long_first
  have h2 := card_visitors_le hL Q b x (d := D * √((j' + 1) * h)) (by linarith) hM
    (fun y hy => (hE.counts (fun i => Q i 0) (by simp) y hy).2.1) hE.long_second
  unfold visitorCount visitors
  push_cast
  linarith

open Classical in
/-- Scale cost independent of the number of particles and the torus side. -/
def armBudget (c C K D : ℝ) : ℝ :=
  max (32 * (1 + D ^ 2)) (8 * (2 * (27818127 * C + c)) * (1024 * K) ^ 3)

theorem armBudget_one (c C K D : ℝ) : 1 ≤ armBudget c C K D :=
  le_trans (by nlinarith [sq_nonneg D]) (le_max_left _ _)

/-- The sum of all possible interactions during a short arm is small. -/
theorem budget {B s δ : ℝ} (hc : 0 < c) (hC : 0 < C) (hs : 0 < s)
    (hs1 : 1 ≤ s) (hδ : 0 < δ) (hsK : s ^ 2 ≤ 1024 * K) (hB : armBudget c C K D ≤ B)
    (ht : δ ≤ 2 * s ^ 2 / B) :
    δ ≤ s ^ 2 / 16 ∧ D * √δ ≤ s / 4 ∧ (2 * (27818127 * C + c)) * s ^ 3 * δ ≤ 1 / 4 := by
  have hB₁ : 32 * (1 + D ^ 2) ≤ B := (le_max_left _ _).trans hB
  have hB₂ : 8 * (2 * (27818127 * C + c)) * (1024 * K) ^ 3 ≤ B := (le_max_right _ _).trans hB
  have hB0 : 0 < B := by nlinarith [sq_nonneg D]
  have h1 := (le_div_iff₀ hB0).mp ht
  have h2 := mul_le_mul_of_nonneg_right hB₁ hδ.le
  have h3 : 0 ≤ D ^ 2 * δ := by positivity
  refine ⟨by linarith, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hδ.le]
    linarith
  · let W := 2 * (27818127 * C + c)
    have hW : 0 < W := by unfold W; positivity
    calc W * s ^ 3 * δ ≤ W * s ^ 3 * (2 * s ^ 2 / B) := by gcongr
      _ = (8 * W * s ^ 5) / B / 4 := by ring
      _ ≤ _ := by
        have hl : s ^ 5 ≤ (1024 * K) ^ 3 := by
          exact (pow_le_pow_right₀ hs1 (by decide : 5 ≤ 2 * 3)).trans
            ((pow_mul s 2 3).le.trans (pow_le_pow_left₀ (sq_nonneg _) hsK 3))
        have : 8 * W * s ^ 5 ≤ B := le_trans (by gcongr) hB₂
        exact div_le_div_of_nonneg_right ((div_le_one hB0).mpr this) (by norm_num)

variable [Profile] [Local.Access]

open Classical in
theorem card_strong_ge {B : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hh : 0 < h) (m : ℕ)
    (hc : 0 < c) (hC : 0 < C) (hD : 0 < D) (hK : 256 * energyUnit ≤ K) (hB : armBudget c C K D ≤ B)
    (hs : IsScale ρ L K B k ((j' + 1) * h))
    (hr : 0 < ζ) (hr1 : ζ ≤ L / k) (ha : 140608 * C * ρ * ζ ^ 3 ≤ ν)
    (hE : IsGoodEnvironment ρ L ζ c C (c / 200) D h P Q b x) :
    c / 4 * (ρ * (L / k) ^ 3) ≤ (Finset.univ.filter fun i => boxOf L k (P i 0) = x ∧
      IsStrong (softCore ρ) L h m (L / k) ζ ν P Q b i).card := by
  have hs0 : 0 < L / k := div_pos hL (by exact_mod_cast NeZero.pos k)
  have hs1 : 1 ≤ L / k := by
    have h1 := hK.trans hs.side_lower
    have hbig := side_large h1
    nlinarith
  have hs2 : (L / k) ^ 2 ≤ 1024 * K := by
    have h1 := hs.side_upper
    linarith [side_small (sq_nonneg _) h1, sq_nonneg (L / k)]
  have hside : 2 < L := by
    have hbig := side_large (hK.trans hs.side_lower)
    have hk : (1:ℝ) ≤ k := by exact_mod_cast NeZero.one_le
    nlinarith [div_le_self hL.le hk]
  obtain ⟨ht, hd, hb⟩ := budget hc hC hs0 hs1 (by positivity : 0 < (j' + 1 : ℝ) * h) hs2 hB hs.time_upper
  have hN := visitorCount_le hρ hL hc hC hd hE
  have hcost : (visitorCount L P Q b x : ℝ) * ((j' + 1 : ℝ) * h / ρ) ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ (j' + 1 : ℝ) * h / ρ)).trans ?_
    convert! hb using 1
    field_simp
    <;> ring
  have harea : 140608 * (C * (ρ * (L / k) ^ 3)) * ζ ^ 3 ≤ ν * (L / k) ^ 3 := by
    linarith [mul_le_mul_of_nonneg_right ha (pow_nonneg hs0.le 3)]
  refine le_trans ?_ ((half_le_card_candidates hρ hL hc hD hd hE).trans ?_)
  · gcongr; linarith
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.box,
      strong_short hρ hside hL hh hs1 ht m hi' hd hcost hr hr1 (by positivity)
        (fun y hy => (hE.counts (fun i => Q i 0) (by simp) y hy).2.1) harea⟩

end Environment

end Reserve
end Bulk

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.ScanRelabel
public import Bulk.ScanBridge
public import Bulk.RareArms
public import Bulk.VisitBoundSum

/-! # Exponential moments from local endpoint integrals -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.Scan

open VisitBound RareArms

abbrev Charges (n r : ℕ) := Fin n → (Fin n → Arm r) → Space → Space → ℝ

def takeEnds {n r : ℕ} (Y : Charges n r) (i : Fin n) (W : Fin n → Arm r) (w : Arm r) :=
  Y i W (w 0) (w (Fin.last r))

variable [ThermalWindow] [Regime]

set_option maxHeartbeats 500000 in
theorem moment {α : ℝ} (hα : 0 < α) :
    ∃ K g ρ₁ : ℝ, 1 ≤ K ∧ 0 < g ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → 1/ρ < ρ₁ → IsLow ρ T → ∀ (L : ℝ) (m n k q' q : ℕ) [NeZero k] (U : Finset (Fin 3 → ZMod k)) (P : ℝ),
        1 ≤ L → ∀ gas : Matter ρ m, (n : ℝ) ≤ 4 * ρ * L ^ 3 → K ≤ (L / k) ^ 2 * energyScale ρ →
        3 ≤ q' → q' ≤ q → 1 ≤ 1 / T / 2 ^ q' * energyScale ρ → 1 / T / 2 ^ q' * energyScale ρ ≤ 2 →
        (L / k) ^ 2 ≤ P → U.Nonempty →
          ∃ p₀ : ℕ, ∀ p ≥ p₀, q ≤ p → ∀ Y : Charges n (2 ^ (p-q)), Adapted (takeEnds Y) →
            (∀ i W a z, 0 ≤ Y i W a z) →
            (∀ i W, Light L (1 / T / 2 ^ q) energyUnit P g U
              (fun a z => ENNReal.ofReal (Real.exp (Y i W a z) - 1))) →
              gridMean gas.core L T m (fun w : Legs n (2 ^ p - 1) => score (takeEnds Y)
                (segment (2 * 2 ^ (p-q')) (2 ^ (p-q)) w)) ≤
                ENNReal.ofReal (2 * Real.exp (2*α * (ρ * U.card * (L / k) ^ 3))) := by
  obtain ⟨C, K, ρ₁, hC, hK, hρ₁, hrare⟩ := exists_adaptive hα
  let κ₂ : ℝ := 1/512
  have hκ₂ : 0 < κ₂ := by unfold κ₂;norm_num
  let sA : ℝ := ∑' i : ℕ, (2 * (i : ℝ) + 1) ^ 3 * Real.exp (-κ₂ * (i : ℝ) ^ 2)
  have hsA : 0 < sA := (summable_colour hκ₂).tsum_pos (fun i => by positivity) 0 (by positivity)
  let g : ℝ := 16*C + 16*sA + 16*C*sA/α
  have hg0 : 0 < g := by unfold g; positivity
  have hgC : C ≤ g / 16 := by unfold g;linarith [show 0 ≤ 16*C*sA/α by positivity]
  have hgsA : Real.exp (-(g/16)) * sA ≤ 1 := by
    have h1 : sA ≤ g / 16 := by unfold g;linarith [show 0 ≤ 16*C*sA/α by positivity]
    calc _ ≤ (g / 16)⁻¹ * (g / 16) := by gcongr; exact exp_neg_le_inv (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hcut : C * sA * Real.exp (-(g/16)) ≤ α := by
    refine (mul_le_mul_of_nonneg_left (exp_neg_le_inv (by positivity : 0 < g/16))
      (by positivity : 0 ≤ C*sA)).trans ?_
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    unfold g
    field_simp
    nlinarith [mul_pos hC hα, mul_pos hsA hα]
  refine ⟨max K energyUnit,g,ρ₁,le_max_of_le_left hK,hg0,hρ₁,fun ρ T hρ hρρ₁ hlow => ?_⟩
  have hmain := hrare ρ T hρ hρρ₁ hlow
  intro L m n k q' q _ U P hL hm hn hKs hq' hq'q hτ1 hτ2 hP hU
  obtain ⟨hKs, h256⟩ := max_le_iff.mp hKs
  have hside : 1 ≤ (L / k) ^ 2 := side_one h256
  have hL0 : 0 < L := one_pos.trans_le hL
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hT := hlow.1
  have hs : 1 ≤ L/k := by nlinarith [div_pos hL0 hk]
  have hτ0 : 0 < 1 / T / 2 ^ q' := by positivity
  have hu := energyUnit_pos
  have hl : 1/energyUnit ≤ 1/T/2^q' := (div_le_iff₀ hu).mpr hτ1
  have hu' : 2*(1/T/2^q') ≤ 1 := by
    have hτ3 : 1 / T / 2 ^ q' * energyUnit ≤ 2 := hτ2
    nlinarith [energyUnit_ge]
  -- the colours
  let b : Fin (k + 1) → ℝ := fun d => g / 16 + κ₂ * ((d : ℕ) : ℝ) ^ 2
  let Ω : Fin (k + 1) → Finset (Fin 3 → ZMod k) := fun d => boxNear (d : ℕ) U
  have hb : ∀ d, C ≤ b d := fun d => hgC.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨p₀, hp₀⟩ := hmain L m n k q q' (k + 1) hL hm hn (NeZero.pos k) hKs hq' hq'q hτ1 hτ2 b Ω hb
    ((sum_exp_colours_le hκ₂ _).trans hgsA)
  refine ⟨p₀, fun p hp hqp Y hy hy₀ hyb => ?_⟩
  have hh : 0 < 1 / T / 2 ^ p := by positivity
  have hδ : ((2 ^ (p - q) : ℕ) : ℝ) * (1 / T / 2 ^ p) = 1 / T / 2 ^ q := by
    have h1 : (2 : ℝ) ^ p = 2 ^ (p - q) * 2 ^ q := by rw [← pow_add, Nat.sub_add_cancel hqp]
    rw [h1]
    push_cast
    field_simp
  have hδτ : 1 / T / 2 ^ q ≤ 1 / T / 2 ^ q' := by
    gcongr
    exact one_le_two
  have key := hp₀ p hp hqp _ hy (fun i W w => hy₀ i W _ _) (by
      intro i W σ₁ σ₂ x x' h1 h2 h3 h4
      obtain ⟨M, hMk, hMx, hMx', hM⟩ := exists_colour L hU x x'
      have h5 := (show Light L (((2 ^ (p-q) : ℕ):ℝ) * (1/T/2^p)) energyUnit P g U
          (fun a z => ENNReal.ofReal (Real.exp (Y i W a z) - 1)) by rw [hδ];exact hyb i W).bridge
        hL0 hh Nat.one_le_two_pow hs hP hM hu (hl.trans h1) (h2.trans hu') (hl.trans h3)
        (h4.trans hu') (by rw [hδ];linarith [show 0 < 1/T/2^q by positivity])
        (by rw [hδ];linarith [show 0 < 1/T/2^q by positivity]) (by rw [hδ];linarith)
      rw [hδ] at h5
      refine h5.trans (ENNReal.ofReal_le_ofReal ?_)
      have hheat : 0 ≤ heat (2 * (σ₁ + 1 / T / 2 ^ q + σ₂)) (x' - x) :=
        Unfold.heat_nonneg (by have := hτ0.trans_le h1; have := hτ0.trans_le h3; positivity) _
      have h6 := Finset.single_le_sum (f := fun d => Real.exp (-2 * b d) *
        (boxRegion L k (Ω d)).indicator 1 x * (boxRegion L k (Ω d)).indicator 1 x' *
          heat (2 * (σ₁ + 1 / T / 2 ^ q + σ₂)) (x' - x))
        (fun d _ => mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (indicator_nonneg (fun _ _ => zero_le_one) _))
          (indicator_nonneg (fun _ _ => zero_le_one) _)) hheat)
        (Finset.mem_univ (⟨M, Nat.lt_succ_of_le hMk⟩ : Fin (k + 1)))
      refine le_trans (le_of_eq ?_) h6
      have h7 : x ∈ boxRegion L k (Ω ⟨M, Nat.lt_succ_of_le hMk⟩) := hMx
      have h8 : x' ∈ boxRegion L k (Ω ⟨M, Nat.lt_succ_of_le hMk⟩) := hMx'
      simp only [indicator_of_mem h7, indicator_of_mem h8, Pi.one_apply, mul_one, b, κ₂])
  have hsum : ∑ d, ρ * (Ω d).card * (L / k) ^ 3 * Real.exp (-b d) ≤
      ρ * (L / k) ^ 3 * U.card * (Real.exp (-(g / 16)) * sA) := by
    refine le_trans (le_of_eq ?_) (sum_area_le (g := g) hκ₂
      (by positivity : 0 ≤ ρ * (L / k) ^ 3) U (k + 1))
    exact Finset.sum_congr rfl fun d _ => by simp only [Ω, b]; ring
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  have hcard : (1 : ℝ) ≤ U.card := by exact_mod_cast hU.card_pos
  have hA : ρ ≤ ρ * U.card * (L/k)^3 := (le_mul_of_one_le_right hρ.le hcard).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs))
  linarith only [mul_le_mul_of_nonneg_left hsum hC.le,
    mul_le_mul_of_nonneg_right hcut (by positivity : 0 ≤ ρ * U.card * (L/k)^3),
    mul_le_mul_of_nonneg_left hA hα.le]

end Bulk.Scan

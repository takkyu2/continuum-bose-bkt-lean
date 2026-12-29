-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.MatterInsert
public import Bulk.RareArmsMain

public import Bulk.LocalRequirement
public import Bulk.GridLaw
import Bulk.Slab
import Bulk.FieldBound
import Bulk.Batch
import Bulk.RareArmsConst

/-!
# Rare arms

An arm is the path of a particle during a part `τ` of the period. If a free path from `x` to `x'` passes a
test only at a cost `exp(-2 b_d)` that depends on a region `Ω_d` with `x, x' ∈ Ω_d`, then the number of
particles that pass the test has exponential moments, in spite of the interaction.
-/

public section

open MeasureTheory Set
open scoped ENNReal

open BoseGas2D.Gas

namespace Bulk

variable [ThermalWindow] [Regime]

/-- The region covered by a set of boxes. -/
@[expose] def boxRegion (L : ℝ) (k : ℕ) (B : Finset (Fin 3 → ZMod k)) : Set Space := {x | boxOf L k x ∈ B}

open RareArms in
/-- A test may examine all earlier paths, without any independence assumption. -/
theorem exists_adaptive {α : ℝ} (hα : 0 < α) :
    ∃ C K ρ₁ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → 1 / ρ < ρ₁ → IsLow ρ T → ∀ (L : ℝ) (m n k q q' D : ℕ), 1 ≤ L → ∀ gas : Matter ρ m, (n : ℝ) ≤ 4 * ρ * L ^ 3 →
        0 < k → K ≤ (L / k) ^ 2 * energyScale ρ → 3 ≤ q' → q' ≤ q →
        1 ≤ 1 / T / 2 ^ q' * energyScale ρ → 1 / T / 2 ^ q' * energyScale ρ ≤ 2 →
        ∀ (b : Fin D → ℝ) (Ω : Fin D → Finset (Fin 3 → ZMod k)), (∀ d, C ≤ b d) → ∑ d, Real.exp (-b d) ≤ 1 →
          ∃ p₀ : ℕ, ∀ p ≥ p₀, q ≤ p → ∀ y : Fin n → (Fin n → Arm (2 ^ (p-q))) → Arm (2 ^ (p-q)) → ℝ,
            Adapted y → (∀ i W w, 0 ≤ y i W w) →
            (∀ l W σ₁ σ₂ x x', 1 / T / 2 ^ q' ≤ σ₁ → σ₁ ≤ 2 * (1 / T / 2 ^ q') →
              1 / T / 2 ^ q' ≤ σ₂ → σ₂ ≤ 2 * (1 / T / 2 ^ q') →
              bridgeIntegral (1 / T / 2 ^ p) σ₁ σ₂ (2 ^ (p - q))
                (fun w => ENNReal.ofReal (Real.exp (y l W w) - 1)) x x' ≤
              ENNReal.ofReal (∑ d, Real.exp (-2 * b d) *
                (boxRegion L k (Ω d)).indicator 1 x * (boxRegion L k (Ω d)).indicator 1 x' *
                  heat (2 * (σ₁ + 1 / T / 2 ^ q + σ₂)) (x' - x))) →
            gridMean gas.core L T m (fun w : Legs n (2 ^ p - 1) => score y
              (segment (2 * 2 ^ (p-q')) (2 ^ (p-q)) w)) ≤
              ENNReal.ofReal (2 * Real.exp (C * ∑ d, ρ * (Ω d).card * (L / k) ^ 3 *
                Real.exp (-b d) + α * ρ)) := by
  let C₃ := Local.heatCoeff ThermalWindow.upper
  have hC₃ : 0 < C₃ := (Classical.choose_spec (exists_pheat_box_le
    (Local.unit ThermalWindow.upper) (Local.unit_ge _) one_le_two)).1
  have hheat := (Classical.choose_spec (exists_pheat_box_le
    (Local.unit ThermalWindow.upper) (Local.unit_ge _) one_le_two)).2
  have hls := lineSum_pos
  obtain ⟨C_F, K_F, ρ_F, hC_F, hK_F, hρ_F, hF⟩ :=
    exists_field_bound (640 * C₃ * lineSum ^ 3) (by positivity) (le_max_right _ _)
  obtain ⟨C_I, hC_I, _, hI⟩ := Matter.insert
  obtain ⟨ρ_I, hρ_I, hI⟩ := hI (α / 10) (by positivity)
  have hunit := energyUnit_pos
  refine ⟨10 * C_F + 16 * lineSum ^ 3 + 160 * C_I + 1, max K_F 2,
    min (min ρ_F ρ_I) (1 / energyUnit^3), by positivity, le_max_of_le_left hK_F,
    lt_min (lt_min hρ_F hρ_I) (one_div_pos.mpr (pow_pos hunit 3)), ?_⟩
  intro ρ T hρ hρ1 hlow
  obtain ⟨hu, huρ, huT⟩ := scales_of_isLow hρ (hρ1.trans_le (min_le_right _ _)) hlow
  have hT := hlow.1
  have hF := hF ρ T hρ (hρ1.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hlow
  have hI := hI ρ T hρ (hρ1.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hlow
  intro L m n k q q' D hLL hm hn hk hK hq' hqq hτ1 hτ2 b Ω hbC hbs
  let v := hm.core
  have hv : IsRepulsive v := hm.rep hρ
  have hL : 0 < L := one_pos.trans_le hLL
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hbU : 1 ≤ 1 / T / 2 ^ q' * energyUnit := hτ1
  have hheat' := hheat (1/T/2^q') hbU
  have hU2 : 2 ≤ energyScale ρ := by unfold energyScale; linarith [energyUnit_ge]
  generalize energyScale ρ = u at *
  have hτ : 0 < 1 / T / 2 ^ q' := by positivity
  have hRτ : (2 : ℝ) ^ q' * (1 / T / 2 ^ q') = 1 / T := by field_simp
  have hRu : u / T = 2 ^ q' * (1 / T / 2 ^ q' * u) := by rw [← mul_assoc, hRτ]; ring
  have hR80 : (80 : ℝ) ≤ 2 ^ q' := by
    have h1 : (160 : ℝ) ≤ 2 ^ q' * (1 / T / 2 ^ q' * u) := by rw [← hRu]; exact huT
    have h2 := mul_le_mul_of_nonneg_left hτ2 (by positivity : (0 : ℝ) ≤ 2 ^ q')
    linarith
  have hb1 : ∀ d, 1 ≤ b d := fun d => by
    have h1 := hbC d; have h2 := pow_nonneg lineSum_pos.le 3; linarith
  have hbI : ∀ d, 160 * C_I ≤ b d := fun d => by
    have h1 := hbC d; have h2 := pow_nonneg lineSum_pos.le 3; linarith
  have hτs : 1 / T / 2 ^ q' ≤ (L / k) ^ 2 :=
    le_of_mul_le_mul_right (hτ2.trans ((le_max_right _ _).trans hK)) hu
  obtain ⟨M, hM, hl, hl', hM2⟩ := exists_fine_boxes (by positivity : 0 < L / k) hτ hτs
  have : NeZero (k * M) := ⟨(Nat.mul_pos hk hM).ne'⟩
  have hside : L / (k * M : ℕ) = L / k / M := by push_cast; rw [div_div]
  have hWf : IsField L fun x => ∑ d, Real.exp (-b d) *
      boxField L k (Ω d) (640 * C₃ * lineSum ^ 3 * u) x :=
    IsField.sum Finset.univ (fun d => Real.exp (-b d)) fun d => isField_boxField hL k (Ω d) _
  have hW0 : ∀ x, 0 ≤ ∑ d, Real.exp (-b d) * boxField L k (Ω d) (640 * C₃ * lineSum ^ 3 * u) x :=
    fun x => Finset.sum_nonneg fun d _ => mul_nonneg (Real.exp_pos _).le (by
      unfold boxField; split_ifs <;> positivity)
  have hfield := boseTrace_states_le (m:=m) hv.measurable hL hT hk hn ((le_max_left _ _).trans hK)
    (Ω := Ω) hbs fun n k B => hF L m n k B hLL hm
  let E := C_F * u / T * (ρ * (L / k) ^ 3 * ∑ d, Real.exp (-b d) * ((Ω d).card : ℝ))
  let gap := α / 10 * u / T * ρ
  have hfield' : ∀ i ≤ n, boseTrace L i (fieldEnergy v L m fun x =>
        ∑ d, Real.exp (-b d) * boxField L k (Ω d) (640 * C₃ * lineSum ^ 3 * u) x) (1 / T) ≤
      Real.exp (E + gap) * (Real.exp (C_I * u / T * ((n - i : ℕ) : ℝ)) * fieldTrace v L T m n 0) := by
    intro i hi
    have h8 : (n : ℝ) ≤ 8 * ρ * L ^ 3 := by linarith [show 0 < ρ * L ^ 3 by positivity]
    have he := hI L m n hm hLL h8 (n - i) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hi] at he
    refine (hfield i hi).trans ((mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq ?_)
    unfold gap E
    rw [Real.exp_add, Real.exp_add]
    ring
  have hz : ∀ d, C_I * u / T ≤ 2 ^ q' * b d / 80 := by
    intro d
    rw [mul_div_assoc, hRu]
    have h1 : C_I * (2 ^ q' * (1 / T / 2 ^ q' * u)) ≤ C_I * (2 ^ q' * 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ2 (by positivity)) hC_I.le
    have h2 := mul_le_mul_of_nonneg_left (hbI d) (by positivity : (0 : ℝ) ≤ 2 ^ q')
    linarith
  obtain ⟨p₀, hp₀2, hp₀⟩ := exists_fine_grid (D := D) (k := k) (M := M) (C := C₃) hv.measurable hL hT
    hτ hb1 m n hWf
  refine ⟨p₀, fun p hp hqp y hy hy0 hyb => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp₀ p hp
  have hl3 : (L / k / M)^3 ≤ 1/T/2^q' := by
    have ht1 : 1/T/2^q' ≤ 1 := by nlinarith
    have hs0 : 0 < L / k / M := by positivity
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) (by nlinarith)).trans hl
  have hmain := gridMean_le_of_scales (Ω := Ω) hk hM hv one_le_two hC₃ hheat' hL hT hb1 (by rw [hside]; exact hl3)
    (by rw [hside]; exact hl') hq' hqq hqp (hp₀2.trans hp) rfl hR80
    (stateW_le_fields hk hM L hτ hC₃ hb1 hτ1) hW0 hWf hz hfield' h1 h2 h3 h4 h5 hy hy0 hyb
  have h8r : 5 * 2 ^ (p - q') ≤ 2 ^ p := by
    calc 5 * 2 ^ (p - q') ≤ 2 ^ 3 * 2 ^ (p - q') := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ (3 + (p - q')) := (pow_add _ _ _).symm
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hKR : ((5 * 2 ^ (p - q') : ℕ) : ℝ) * 2 ^ q' = 5 * ((2 ^ p : ℕ) : ℝ) := by
    have h6 : (2 : ℝ) ^ p = 2 ^ (p - q') * 2 ^ q' := by rw [← pow_add]; congr 1; omega
    push_cast
    rw [h6]
    ring
  have hexp := exponent_le (ℓ := lineSum) (C_F := C_F) (C_I := C_I)
    (N := ∑ d, Real.exp (-b d) * ((Ω d).card : ℝ)) (Nat.cast_nonneg (5 * 2 ^ (p - q')))
    (Nat.cast_le.2 h8r) hKR hτ hρ hτ1 hτ2 lineSum_pos (by positivity : 0 < L / k) (Nat.cast_nonneg M)
    (fine_count (by positivity) (by linarith) hτ hτ1 huρ hM2)
    (Finset.sum_nonneg fun d _ => mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) hC_F.le hC_I.le
  have hQ : ∑ d, ρ * (Ω d).card * (L / k) ^ 3 * Real.exp (-b d) =
      ρ * (L / k) ^ 3 * ∑ d, Real.exp (-b d) * ((Ω d).card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [hQ]
  refine le_of_pow_le_scaled (by positivity) h8r hmain ?_
  have hgap : ((5 * 2 ^ (p - q') : ℕ) : ℝ) * gap ≤ ((2 ^ p : ℕ) : ℝ) * (α * ρ) := by
    unfold gap
    rw [mul_div_assoc, hRu]
    calc
      _ = (((5 * 2 ^ (p - q') : ℕ) : ℝ) * 2 ^ q') * (α / 10 * ρ) * (1 / T / 2 ^ q' * u) := by ring
      _ ≤ (5 * ((2 ^ p : ℕ) : ℝ)) * (α / 10 * ρ) * 2 := by rw [hKR]; gcongr
      _ = _ := by ring
  unfold E
  rw [mul_div_assoc C_F, hRu]
  linarith only [hexp, hgap]

open RareArms in
/-- **Rare arms.** `y` is a nonnegative function of the path during the time `τ = β/2^q`. The hypothesis
concerns free paths that begin before and end after this time by an amount between `τ'` and `2τ'`, where
`τ' = β/2^{q'} ≥ τ` is of the order `1/u`. -/
theorem exists_rare_arms {α : ℝ} (hα : 0 < α) :
    ∃ C K ρ₁ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → 1 / ρ < ρ₁ → IsLow ρ T →
      ∀ (L : ℝ) (m n k q q' D : ℕ), 1 ≤ L → ∀ gas : Matter ρ m, (n : ℝ) ≤ 4 * ρ * L ^ 3 →
        0 < k → K ≤ (L / k) ^ 2 * energyScale ρ → 3 ≤ q' → q' ≤ q →
        1 ≤ 1 / T / 2 ^ q' * energyScale ρ → 1 / T / 2 ^ q' * energyScale ρ ≤ 2 →
        ∀ (b : Fin D → ℝ) (Ω : Fin D → Finset (Fin 3 → ZMod k)), (∀ d, C ≤ b d) → ∑ d, Real.exp (-b d) ≤ 1 →
          ∃ p₀ : ℕ, ∀ p ≥ p₀, q ≤ p → ∀ y : (Fin (2 ^ (p - q) + 1) → Space) → ℝ, Measurable y →
            (∀ w, 0 ≤ y w) → (∀ w (u : Fin 3 → ℤ), y (fun i => w i + period L u) = y w) →
            (∀ σ₁ σ₂ x x', 1 / T / 2 ^ q' ≤ σ₁ → σ₁ ≤ 2 * (1 / T / 2 ^ q') →
              1 / T / 2 ^ q' ≤ σ₂ → σ₂ ≤ 2 * (1 / T / 2 ^ q') →
              bridgeIntegral (1 / T / 2 ^ p) σ₁ σ₂ (2 ^ (p - q))
                (fun w => ENNReal.ofReal (Real.exp (y w) - 1)) x x' ≤
              ENNReal.ofReal (∑ d, Real.exp (-2 * b d) *
                (boxRegion L k (Ω d)).indicator 1 x * (boxRegion L k (Ω d)).indicator 1 x' *
                  heat (2 * (σ₁ + 1 / T / 2 ^ q + σ₂)) (x' - x))) →
            gridMean gas.core L T m (fun w : Legs n (2 ^ p - 1) => ENNReal.ofReal (Real.exp
              (∑ i, y fun k => w i ⟨min k (2 ^ p - 1), by omega⟩))) ≤
              ENNReal.ofReal (2 * Real.exp (C * ∑ d, ρ * (Ω d).card * (L / k) ^ 3 *
                Real.exp (-b d) + α * ρ)) := by
  obtain ⟨C,K,ρ₁,hC,hK,hρ₁,bound⟩ := exists_adaptive hα
  refine ⟨C,K,ρ₁,hC,hK,hρ₁,fun ρ T hρ hρ₁ ht => ?_⟩
  have hb := bound ρ T hρ hρ₁ ht
  intro L m n k q q' D hL x hn hk hs hq' hqq hτ hτ' b Ω hb' hbs
  obtain ⟨p₀,hp₀⟩ := hb L m n k q q' D hL x hn hk hs hq' hqq hτ hτ' b Ω hb' hbs
  refine ⟨p₀,fun p hp hqp y hy hy0 hyp hyb => ?_⟩
  have hrr : 2 ^ (p - q) ≤ 2 ^ (p - q') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h8r : 8 * 2 ^ (p - q') ≤ 2 ^ p := by
    calc 8 * 2 ^ (p - q') = 2 ^ (3 + (p - q')) := by rw [pow_add]; norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have har : 2 * 2 ^ (p - q') + 2 ^ (p - q) ≤ 2 ^ p - 1 := by omega
  have hh : Adapted (n:=n) (fun _ _ w => y w) := ⟨fun _ => hy.comp measurable_snd,fun _ _ _ _ => rfl⟩
  have hmain := hp₀ p hp hqp _ hh (fun _ _ => hy0) (fun _ _ => hyb)
  simp_rw [score_prod (n:=n) (y:=fun _ _ w => y w) (fun _ _ => hy0),segment_eq har] at hmain
  rw [gridMean_test_eq (x.rep hρ) (one_pos.trans_le hL) ht.1 m n har hy hy0 hyp]
  exact hmain

end Bulk

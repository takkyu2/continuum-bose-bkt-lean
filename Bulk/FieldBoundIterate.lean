-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.Matter

public import Bulk.LocalRequirement
public import Bulk.FieldBoundStep
import Bulk.FieldBoundScale
import Bulk.LegsBasic

/-!
# The best constant of the field bound

The step is repeated, so that the constant of the first bound disappears. The two fields of the main
statements satisfy the hypotheses of the step.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Bulk.FieldBound

open Unfold

/-! ### The best constant -/

/-- A first bound, with a constant that may depend on everything. -/
theorem exists_hasField {v : Space → ℝ≥0∞} (hv : Measurable v) {L T u ρ : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hu : 0 < u) (hρ : 0 < ρ) (m k n : ℕ) [NeZero k] :
    ∃ G, 0 ≤ G ∧ HasField v L T u ρ m k n G := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  let g : Fin (n + 1) × Finset (Fin 3 → ZMod k) → ℝ := fun p =>
    |Real.log (fieldTrace v L T m p.1 (fun X => u * boxCount L k p.2 X) /
      fieldTrace v L T m p.1 0)| / (u / T * (ρ * p.2.card * (L / k) ^ 3))
  obtain ⟨G, hG⟩ := (finite_range g).bddAbove
  refine ⟨max G 0, le_max_right _ _, fun j hj B hB => ?_⟩
  have h1 : g (⟨j, by omega⟩, B) ≤ max G 0 := (hG ⟨_, rfl⟩).trans (le_max_left _ _)
  have hB' : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hX : 0 < u / T * (ρ * B.card * (L / k) ^ 3) := by positivity
  have hZ : 0 < fieldTrace v L T m j 0 := fieldTrace_pos hv hL hT m j (isPotential_const L j 0)
  have hZ1 : 0 < fieldTrace v L T m j (fun X => u * boxCount L k B X) :=
    fieldTrace_pos hv hL hT m j (isPotential_const_mul (isPotential_boxCount hL k B j) u)
  simp only [g] at h1
  rw [div_le_iff₀ hX] at h1
  rw [← div_le_iff₀ hZ, ← Real.log_le_iff_le_exp (div_pos hZ1 hZ)]
  exact (le_abs_self _).trans h1

theorem HasField.mono {v : Space → ℝ≥0∞} {L T u ρ G : ℝ} {m k n n' : ℕ} (h : HasField v L T u ρ m k n G)
    (hn : n' ≤ n) : HasField v L T u ρ m k n' G := fun j hj => h j (hj.trans hn)

/-- **The best constant.** The step `G ↦ C + G/2` leads to the constant `2C`. -/
theorem hasField_of_step {v : Space → ℝ≥0∞} {L T u ρ C G : ℝ} {m k n : ℕ} (hC : 0 ≤ C) (hG0 : 0 ≤ G)
    (hG : HasField v L T u ρ m k n G)
    (h : ∀ G, 0 ≤ G → HasField v L T u ρ m k n G → HasField v L T u ρ m k n (C + G / 2)) :
    HasField v L T u ρ m k n (2 * C) := by
  have h1 : ∀ r : ℕ, HasField v L T u ρ m k n (2 * C + (G - 2 * C) * (1 / 2) ^ r) := by
    intro r
    induction r with
    | zero => rwa [pow_zero, mul_one, add_sub_cancel]
    | succ r ih =>
      have h0 : (0 : ℝ) < (1 / 2) ^ r := by positivity
      have h3 : ((1 : ℝ) / 2) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 := h _ (by nlinarith) ih
      rwa [show C + (2 * C + (G - 2 * C) * (1 / 2) ^ r) / 2 =
        2 * C + (G - 2 * C) * (1 / 2) ^ (r + 1) by ring] at h2
  intro j hj B hB
  have h2 : Tendsto (fun r : ℕ => 2 * C + (G - 2 * C) * (1 / 2 : ℝ) ^ r) atTop (𝓝 (2 * C)) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (G - 2 * C)
    simpa using this.const_add (2 * C)
  exact ge_of_tendsto' (((Real.continuous_exp.tendsto _).comp (h2.mul_const _)).mul_const _)
    fun r => h1 r j hj B hB

/-! ### The field on boxes -/

theorem boxCount_local (L : ℝ) {k i n : ℕ} (B : Finset (Fin 3 → ZMod k)) (e : Fin i → Fin n)
    (X : Fin n → Space) (hX : ∀ a ∉ range e, boxOf L k (X a) ∉ B) :
    boxCount L k B X ≤ boxCount L k B (X ∘ e) := by
  classical
  unfold boxCount
  refine (Finset.card_le_card (t := (Finset.univ.filter fun a =>
    boxOf L k ((X ∘ e) a) ∈ B).image e) fun a ha => ?_).trans Finset.card_image_le
  have ha := (Finset.mem_filter.1 ha).2
  by_cases h : a ∈ range e
  · obtain ⟨b, rfl⟩ := h
    exact Finset.mem_image_of_mem e (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)
  · exact absurd ha (hX a h)

theorem formEnergy_nonneg {v : Space → ℝ≥0∞} (L : ℝ) (m : ℕ) {n : ℕ} (f : (Fin n → Space) → ℝ) :
    0 ≤ formEnergy L (energy v L m) f :=
  integral_nonneg fun X => add_nonneg (gradSq_nonneg f X)
    (mul_nonneg (energy_nonneg v L m X) (sq_nonneg _))

theorem boxCount_form {v : Space → ℝ≥0∞} {L w : ℝ} (hL : 0 < L) (hw : 0 ≤ w) (m k : ℕ)
    (B : Finset (Fin 3 → ZMod k)) (i : ℕ) {f : (Fin i → Space) → ℝ} (hf : IsNice L f) :
    ∫ X in cells (Fin i) L, w * boxCount L k B X * f X ^ 2 ≤
      4⁻¹ * formEnergy L (energy v L m) f + w * i * ∫ X in cells (Fin i) L, f X ^ 2 := by
  have h1 := formEnergy_nonneg (v := v) L m f
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun X => by positivity)
    ((hf.sq.integrableOn hL).const_mul _) (ae_of_all _ fun X => ?_)
  have h2 : (boxCount L k B X : ℝ) ≤ i := by
    unfold boxCount
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  simp only
  gcongr

/-! ### The general statement -/

variable [ThermalWindow]

/-- **Fields that a quarter of the energy and the order `u` per particle can pay.** -/
theorem exists_general_bound [Regime] : ∃ K : ℝ, 1 ≤ K ∧ ∀ Λ, 0 ≤ Λ → Λ ≤ Local.fieldCap ThermalWindow.upper →
    ∃ C ρ₁ : ℝ, 0 < C ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → 1 / ρ < ρ₁ → IsLow ρ T →
      ∀ (L : ℝ) (m n k : ℕ) [NeZero k] (B : Finset (Fin 3 → ZMod k))
        (W : ∀ i, (Fin i → Space) → ℝ), 1 ≤ L → ∀ gas : Matter ρ m, (n : ℝ) ≤ 4 * ρ * L ^ 3 →
          K ≤ (L / k) ^ 2 * energyScale ρ → B.Nonempty → (∀ i, IsPotential L (W i)) →
          (∀ (i : ℕ) (e : Fin i → Fin n) (X : Fin n → Space), Function.Injective e →
            (∀ a ∉ range e, boxOf L k (X a) ∉ B) → W n X ≤ W i (X ∘ e)) →
          (∀ (i : ℕ) (f : (Fin i → Space) → ℝ), IsNice L f →
            ∫ X in cells (Fin i) L, W i X * f X ^ 2 ≤ 4⁻¹ * formEnergy L (energy gas.core L m) f +
              Λ * energyScale ρ * i * ∫ X in cells (Fin i) L, f X ^ 2) →
          fieldTrace gas.core L T m n (W n) ≤
            Real.exp (C * (energyScale ρ / T * (ρ * B.card * (L / k) ^ 3))) *
              fieldTrace gas.core L T m n 0 := by
  have hunit := energyUnit_pos
  obtain ⟨C₀, hC₀, hstep⟩ := exists_step
  obtain ⟨C₁, ρa, hC₁, hρa, h1⟩ := hstep 1 zero_le_one (Local.cap_ge _)
  refine ⟨max energyUnit (250 * C₀), le_max_of_le_left (by linarith [energyUnit_ge]), fun Λ hΛ hcap => ?_⟩
  obtain ⟨C₂, ρb, hC₂, hρb, h2⟩ := hstep Λ hΛ hcap
  refine ⟨C₂ + C₁, min (1 / (energyUnit * 1)) (min ρa ρb), by positivity, by positivity,
    fun ρ T hρ hρ1 hT => ?_⟩
  obtain ⟨hu, -, -⟩ := low_facts hρ (hρ1.trans_le (min_le_left _ _)) hT
  have h1 := h1 ρ T hρ
    (hρ1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hT
  have h2 := h2 ρ T hρ
    (hρ1.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hT
  intro L m n k _ B W hL hm hn hK hB hW hloc hform
  let v := hm.core
  have hv : IsRepulsive v := hm.rep hρ
  have hL0 : 0 < L := one_pos.trans_le hL
  have hK1 : energyUnit ≤ (L / k) ^ 2 * energyScale ρ := (le_max_left _ _).trans hK
  have hK2 : C₀ ≤ 1 / 250 * ((L / k) ^ 2 * energyScale ρ) := by
    linarith [(le_max_right energyUnit (250 * C₀)).trans hK]
  have hbest : HasField v L T (energyScale ρ) ρ m k n (2 * C₁) := by
    obtain ⟨G₀, hG₀, hG⟩ := exists_hasField hv.measurable hL0 hT.1 hu hρ m k n
    refine hasField_of_step hC₁.le hG₀ hG fun G hG0 hG j hj B hB => ?_
    have h3 := h1 L (1 / 250) G m j k B
      (fun i X => 1 * energyScale ρ * boxCount L k B X) hL hm
      (le_trans (by exact_mod_cast hj) hn) (by norm_num) (by norm_num) hK2 hK1 hB hG0 (hG.mono hj)
      (fun i => isPotential_const_mul (isPotential_boxCount hL0 k B i) _)
      (fun i e X _ hX => mul_le_mul_of_nonneg_left
        (by exact_mod_cast boxCount_local L B e X hX) (by positivity))
      (fun i f hf => boxCount_form hL0 (by positivity) m k B i hf)
    simp only [one_mul] at h3
    rwa [show C₁ + 125 * (1 / 250) * G = C₁ + G / 2 by ring] at h3
  have h4 := h2 L (1 / 250) (2 * C₁) m n k B W hL hm hn (by norm_num)
    (by norm_num) hK2 hK1 hB (by positivity) hbest hW hloc hform
  rwa [show C₂ + 125 * (1 / 250) * (2 * C₁) = C₂ + C₁ by ring] at h4

end Bulk.FieldBound

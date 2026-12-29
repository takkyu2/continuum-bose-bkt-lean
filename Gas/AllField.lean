-- The iteration uses parts of BoseGas2D.Gas.FieldBoundStep and FieldBoundIterate.
-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-- Modified to use a temperature-dependent local estimate for a fixed gas.
module

public import BoseGas2D.Gas.FieldBoundIterate
public import Gas.Price
import BoseGas2D.Gas.LegsBasic
import BoseGas2D.Gas.FieldBoundColour
import BoseGas2D.Gas.IdealRegion

/-!
# The field estimate for arbitrary positive temperature

Only the auxiliary scale u is changed. For the upper bound we can afford a
large constant depending on the two fixed parameters. In particular, the
local occupation estimate can use the scale uρ without changing the physical
interaction 1/ρ or the upper bound on the number of particles.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Disk

open FieldBound Unfold

theorem any_step {ρ T u : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T) (hu : 256 ≤ u) (hTu : T ≤ u) :
    ∃ C K : ℝ, 0 < C ∧ 1 ≤ K ∧ ∀ (L G Λ : ℝ) (m n k : ℕ) [NeZero k]
      (B : Finset (Fin 2 → ZMod k)), 0 < L → 1 ≤ m → (n : ℝ) ≤ 4 * ρ * L ^ 2 →
      K ≤ (L / k) ^ 2 * u → B.Nonempty → 0 ≤ G → 0 ≤ Λ → Λ ≤ 2 →
      HasField (disk ρ) L T u (u * ρ) m k n G →
      fieldTrace (disk ρ) L T m n (fun X => Λ * u * boxCount L k B X) ≤
        Real.exp ((C + G / 2) * (u / T * ((u * ρ) * B.card * (L / k) ^ 2))) *
          fieldTrace (disk ρ) L T m n 0 := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hu0 : 0 < u := hT.trans_le hTu
  obtain ⟨C₀, hC₀, hcol⟩ := exists_colour_bound
  obtain ⟨C₂, hC₂, hideal⟩ := exists_ideal_region_bound
  let v := disk ρ
  have hv : IsRepulsive v := repulsive hρ0
  let C₁ := insertionCost ρ T 8
  have hC₁ : 0 < C₁ := cost_pos hρ0 hT (by norm_num)
  let c : ℝ := 1 / 256
  let H := 2 * (2 + (1 + C₁) + 1) / c
  have hc : 0 < c := by norm_num [c]
  have hH : 1 ≤ H := by unfold H c; linarith
  have hH0 : 0 < H := one_pos.trans_le hH
  have huρ := le_mul_of_one_le_right hu0.le hρ
  refine ⟨25 * (2 * c * H ^ 2 + 3 * C₂ + 1), max u (50 * C₀), by positivity,
    le_max_of_le_left (by linarith), fun L G Λ m n k _ B hL hm hn hK hB hG0 hΛ hΛ' hG => ?_⟩
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hside : 1 ≤ (L / k) ^ 2 := by
    apply le_of_mul_le_mul_right _ hu0
    rw [one_mul]
    exact (le_max_left _ _).trans hK
  have hr : 64 ≤ H * u * ρ := by
    have : u * ρ ≤ H * (u * ρ) := le_mul_of_one_le_left (by positivity) hH
    linarith
  obtain ⟨s, hs0, hs, hloc⟩ := capacity (k := k) hρ (mul_pos hH0 hu0) hr hL
    (by linarith)
  rw [show 4 * (H * u) * ρ = 4 * H * (u * ρ) by ring] at hs
  have hloc' : ∀ i, BoxCost v L m k s (c * H * u) i := by
    rw [show c * H * u = H * u * (1 / 256) by unfold c; ring]
    exact hloc m hm
  have hHu : (Λ + (1 + C₁) + 1) * u ≤ 2⁻¹ * (c * H * u) := by
    unfold H c
    nlinarith
  let W := fun (i : ℕ) (X : Fin i → Plane) => Λ * u * boxCount L k B X
  have hW := fun i => isPotential_const_mul (isPotential_boxCount hL k B i) (Λ * u)
  obtain ⟨D, hDm, hDp, hD, hcol⟩ := hcol hv.measurable L (1 / 50 * u) (1 / T) m n k B W hL
    (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith [(le_max_right _ _).trans hK])
    hW (fun i e X _ hX => mul_le_mul_of_nonneg_left
      (by exact_mod_cast boxCount_local L B e X hX) (by positivity))
  have hnn : (n : ℝ) ≤ 8 * ρ * L ^ 2 := by nlinarith [mul_pos hρ0 (pow_pos hL 2)]
  have hZ := canonical_pos hv.measurable hL hT m n
  have hN25 : ((boxNear 2 B).card : ℝ) ≤ 25 * B.card := by
    have h2 : (boxNear 2 B).card ≤ 25 * B.card := (card_boxNear_le 2 B).trans (by omega)
    exact_mod_cast h2
  have hins : ∀ i ≤ n, fieldTrace v L T m (n - i) 0 ≤
      Real.exp (C₁ * u / T * i + u / T * (u * ρ * (boxNear 2 B).card * (L / k) ^ 2)) *
        fieldTrace v L T m n 0 := by
    intro i hi
    have hsub : fieldTrace v L T m (n - i) 0 ≤ Real.exp (C₁ * u / T * i) *
        fieldTrace v L T m n 0 :=
      fieldTrace_sub_le (fun j hj =>
        (canonical_cost hρ0 hL hT (by norm_num) m j hj).trans
          (mul_le_mul_of_nonneg_right (show C₁ ≤ Real.exp (C₁ * u / T) by
            have : C₁ ≤ C₁ * u / T := (le_div_iff₀ hT).mpr (by gcongr)
            linarith [Real.add_one_le_exp (C₁ * u / T)])
            (canonical_pos hv.measurable hL hT m (j + 1)).le)) hnn hi
    exact hsub.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))) hZ.le)
  refine (step_core hv.measurable hL hT hTu (NeZero.pos k) hc hH0 (by norm_num : (0 : ℝ) ≤ 1 / 50)
    (by norm_num) hs0 hs hHu hloc' hins (hB.mono (subset_boxNear 2 B)) hG hW
    (fun i f hf => boxCount_form hL (by positivity) m k B i hf) hD
    (ideal_le hC₂ hideal hL hT hTu huρ (by linarith [(le_max_left _ _).trans hK])
      hDm hDp hD (n + 1)) hcol).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZ.le
  calc _ ≤ (2 * c * H ^ 2 + 3 * C₂ + 1 + 1 / 50 * G) *
        (u / T * (u * ρ * (25 * B.card) * (L / k) ^ 2)) := by gcongr
    _ = _ := by ring

theorem any_field {ρ T u : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T) (hu : 256 ≤ u) (hTu : T ≤ u) :
    ∃ C K : ℝ, 0 < C ∧ 1 ≤ K ∧ ∀ (L : ℝ) (m n k : ℕ) [NeZero k]
      (B : Finset (Fin 2 → ZMod k)), 0 < L → 1 ≤ m → (n : ℝ) ≤ 4 * ρ * L ^ 2 →
      K ≤ (L / k) ^ 2 * u → B.Nonempty →
      fieldTrace (disk ρ) L T m n (fun X => 2 * u * boxCount L k B X) ≤
        Real.exp (C * u / T * (ρ * B.card * (L / k) ^ 2)) *
          fieldTrace (disk ρ) L T m n 0 := by
  obtain ⟨C, K, hC, hK, h⟩ := any_step hρ hT hu hTu
  have hu0 : 0 < u := hT.trans_le hTu
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  refine ⟨2 * C * u, K, by positivity, hK, fun L m n k _ B hL hm hn hK' hB => ?_⟩
  obtain ⟨G₀, hG₀, hG⟩ := exists_hasField (measurable_disk ρ) hL hT hu0
    (mul_pos hu0 hρ0) m k n
  have hbest : HasField (disk ρ) L T u (u * ρ) m k n (2 * C) := by
    refine hasField_of_step hC.le hG₀ hG fun G hG0 hG j hj U hU => ?_
    have h1 := h L G 1 m j k U hL hm (le_trans (by exact_mod_cast hj) hn) hK' hU hG0
      (by norm_num) (by norm_num) (hG.mono hj)
    simpa only [one_mul] using h1
  refine (h L _ 2 m n k B hL hm hn hK' hB (by positivity) (by norm_num) le_rfl hbest).trans_eq ?_
  congr 2
  ring

end BoseGas2D.Gas.Disk

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.CountBoundMany

public import Bulk.LocalRequirement
public import Bulk.CountBoundLong
public import Bulk.Moment
import Bulk.FieldBound
import Bulk.FieldBoundPotential
import Bulk.FieldBoundBoxes

/-! # A common upper tail for the total population of a prescribed collection of cells -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.CountBound
variable [ThermalWindow] [Regime]

theorem total_bound :
    ∃ C K ρ₁ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → 1 / ρ < ρ₁ → IsLow ρ T →
      ∀ (L : ℝ) (m n k : ℕ) (U : Finset (Fin 3 → ZMod k)), 1 ≤ L → ∀ gas : Matter ρ m,
        (n : ℝ) ≤ 4 * ρ * L ^ 3 → 0 < k → K ≤ (L / k) ^ 2 * energyScale ρ → U.Nonempty →
          ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ M : ℝ, ρ*(L/k)^3*U.card ≤ M →
            gridMean gas.core L T m (fun w : Legs n (2 ^ p - 1) =>
              if C*M ≤ (boxCount L k U (fun i => w i 0) : ℝ) then 1 else 0) ≤
              ENNReal.ofReal (4 * Real.exp (-M)) := by
  obtain ⟨C, K₁, ρ₁, hC, hK₁, hρ₁, hfield⟩ := exists_field_bound 1 zero_le_one (Local.cap_ge _)
  obtain ⟨K₂, ρ₂, hK₂, hρ₂, hlong⟩ := exists_long_bound one_pos
  refine ⟨2 * (27 * C + 2), max K₁ K₂, min (Real.exp (-Real.exp 8)) (min ρ₁ ρ₂), by positivity,
    hK₁.trans (le_max_left _ _), by positivity, fun ρ T hρ hρ' hT => ?_⟩
  obtain ⟨q, hq, hτ1, hτ2⟩ := exists_time_scale hρ (hρ'.trans_le (min_le_left _ _)) hT
  have hfield' := hfield ρ T hρ
    (hρ'.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hT
  have hlong' := hlong ρ T hρ
    (hρ'.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hT
  intro L m n k U hL hm hn hk hK hU
  let v := hm.core
  have hv : IsRepulsive v := hm.rep hρ
  have : NeZero k := ⟨hk.ne'⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have hT0 : 0 < T := hT.1
  have hτ : 0 < 1 / T / 2 ^ q := by positivity
  have hu : 0 < energyScale ρ := pos_of_mul_pos_right (by linarith) hτ.le
  obtain ⟨p₂, hY⟩ := hlong' L m n k q U hL hm hn
    ((le_max_right _ _).trans hK) hq hτ1 hτ2 hU
  have hZ := hfield' L m n k (boxNear 1 U) hL hm hn hk
    ((le_max_left _ _).trans hK) (hU.mono (FieldBound.subset_boxNear 1 U))
  have hW : IsPotential L fun X : Fin n → Space =>
      1 * energyScale ρ * (boxCount L k (boxNear 1 U) X : ℝ) :=
    FieldBound.isPotential_const_mul (FieldBound.isPotential_boxCount hL0 k _ n) _
  obtain ⟨p₁, hX⟩ := exists_gridMean_slabSum_le hv hL0 hT0 m n q hW
    (e := C * energyScale ρ * (ρ * (boxNear 1 U).card * (L / k) ^ 3))
    (hZ.trans_eq (by congr 2; ring))
  refine ⟨max q (max p₁ p₂), fun p hp M hM => ?_⟩
  have hqp : q ≤ p := (le_max_left _ _).trans hp
  have hX' := hX p (((le_max_left _ _).trans (le_max_right _ _)).trans hp) hqp
  have hY' := hY p (((le_max_right _ _).trans (le_max_right _ _)).trans hp) hqp
  have hR : C * energyScale ρ * (ρ * (boxNear 1 U).card * (L / k) ^ 3) ≤
      energyScale ρ * (27 * C * (ρ * (L / k) ^ 3 * U.card)) := by
    have h1 : ((boxNear 1 U).card : ℝ) ≤ U.card * 27 := by
      exact_mod_cast FieldBound.card_boxNear_le 1 U
    calc _ ≤ C * energyScale ρ * (ρ * (U.card * 27) * (L / k) ^ 3) := by gcongr
      _ = _ := by ring

  have hm : 0 ≤ M := le_trans (by positivity) hM
  have hR' := hR.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 27*C)) hu.le)
  have hE : ∀ w : Legs n (2 ^ p - 1), 2*(27*C+2)*M ≤ (boxCount L k U (fun i => w i 0) : ℝ) →
        1/T/2^q * (energyScale ρ * ((27*C+2)*M)) ≤
          slabSum T p q (fun X => 1 * energyScale ρ * (boxCount L k (boxNear 1 U) X : ℝ)) w ∨
        (27*C+2)*M ≤ visitCount L U
          {l : Fin (2 ^ (p-q)+1) → Space | IsLong (L/k/7) l} w := by
    intro w hw
    exact many_event hL0 hT0 hu.le hqp U w (by linarith only [hw])
  have hsum := many_numeric hC.le hm hτ.le hτ1 hR'
  have hY'' := hY'.trans (ENNReal.ofReal_le_ofReal (show
      2 * Real.exp (1 * (ρ*(L/k)^3*U.card)) ≤ 2 * Real.exp (1*M) by gcongr))
  exact (gridMean_event_le hv.measurable hL0 hT0 (measurable_slabSum T p q hW.measurable)
    (mul_nonneg zero_le_two (Real.exp_pos _).le) (mul_nonneg zero_le_two (Real.exp_pos _).le)
    hE hX' hY'').trans (ENNReal.ofReal_le_ofReal hsum)

end Bulk.CountBound

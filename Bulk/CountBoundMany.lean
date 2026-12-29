-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.Matter

public import Bulk.LocalRequirement
public import Bulk.CountBoundLong
public import Bulk.Moment
import Bulk.FieldBound
import Bulk.FieldBoundPotential
import Bulk.FieldBoundBoxes

/-!
# Too many particles at the time zero

If all boxes in `U` contain too many particles at the time zero, then the boxes near `U` contain too many
particles during a time of the order `1/u`, or there are many long paths.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.CountBound

variable [ThermalWindow] [Regime]

/-- With `2 R` particles in `U` at the time zero there are at least `R` near `U` in the mean over the
time, or at least `R` visits of long paths. -/
theorem many_event {L T u R : ℝ} (hL : 0 < L) (hT : 0 < T) (hu : 0 ≤ u) {n k p q : ℕ} [NeZero k]
    (hqp : q ≤ p) (U : Finset (Fin 3 → ZMod k)) (w : Legs n (2 ^ p - 1))
    (h : 2 * R ≤ boxCount L k U fun i => w i 0) :
    1 / T / 2 ^ q * (u * R) ≤
        slabSum T p q (fun X => 1 * u * (boxCount L k (boxNear 1 U) X : ℝ)) w ∨
      R ≤ visitCount L U {l : Fin (2 ^ (p - q) + 1) → Space | IsLong (L / k / 7) l} w := by
  refine or_iff_not_imp_right.2 fun hN => ?_
  rw [not_le] at hN
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have ha : 0 < L / k := by positivity
  refine le_slabSum hT hqp fun b hb => ?_
  have h4 := boxCount_zero_le hL (by linarith : L / k / 7 < L / k) U w hb.le
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) hu

theorem many_numeric {C M τ u R : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hτ : 0 ≤ τ) (hτu : 1 ≤ τ * u)
    (hR : R ≤ u * (27 * C * M)) :
    Real.exp (-(τ * (u * ((27 * C + 2) * M)))) * (2 * Real.exp (τ * R)) +
      Real.exp (-((27 * C + 2) * M)) * (2 * Real.exp (1 * M)) ≤ 4 * Real.exp (-M) := by
  have h1 : Real.exp (-(τ * (u * ((27 * C + 2) * M)))) * (2 * Real.exp (τ * R)) ≤
      2 * Real.exp (-M) := by
    rw [mul_left_comm, ← Real.exp_add]
    gcongr
    have h2 := mul_le_mul_of_nonneg_left hR hτ
    have h3 := mul_le_mul_of_nonneg_right hτu hM
    linarith
  have h2 : Real.exp (-((27 * C + 2) * M)) * (2 * Real.exp (1 * M)) ≤ 2 * Real.exp (-M) := by
    rw [mul_left_comm, ← Real.exp_add]
    gcongr
    linarith [mul_nonneg hC hM]
  linarith

open Classical in
/-- **Too many particles** at the time zero. -/
theorem exists_many_bound :
    ∃ C K ρ₁ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → 1 / ρ < ρ₁ → IsLow ρ T →
      ∀ (L : ℝ) (m n k : ℕ) (U : Finset (Fin 3 → ZMod k)), 1 ≤ L → ∀ gas : Matter ρ m,
        (n : ℝ) ≤ 4 * ρ * L ^ 3 → 0 < k → K ≤ (L / k) ^ 2 * energyScale ρ → U.Nonempty →
          ∃ p₀ : ℕ, ∀ p ≥ p₀,
            gridMean gas.core L T m (fun w : Legs n (2 ^ p - 1) => if ∀ b ∈ U, C * (ρ * (L / k) ^ 3) <
                (Finset.univ.filter fun i => boxOf L k (w i 0) = b).card then 1 else 0) ≤
              ENNReal.ofReal (4 * Real.exp (-(ρ * (L / k) ^ 3 * U.card))) ∧
            gridMean gas.core L T m (fun w : Legs n (2 ^ p - 1) =>
              ENNReal.ofReal ((boxCount L k U (fun i => w i 0) : ℝ)^2)) ≤
              ENNReal.ofReal ((4*(C * (ρ * (L/k)^3*U.card)))^2+256) := by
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
  refine ⟨max q (max p₁ p₂), fun p hp => ?_⟩
  have hqp : q ≤ p := (le_max_left _ _).trans hp
  have hX' := hX p (((le_max_left _ _).trans (le_max_right _ _)).trans hp) hqp
  have hY' := hY p (((le_max_right _ _).trans (le_max_right _ _)).trans hp) hqp
  have hR : C * energyScale ρ * (ρ * (boxNear 1 U).card * (L / k) ^ 3) ≤
      energyScale ρ * (27 * C * (ρ * (L / k) ^ 3 * U.card)) := by
    have h1 : ((boxNear 1 U).card : ℝ) ≤ U.card * 27 := by
      exact_mod_cast FieldBound.card_boxNear_le 1 U
    calc _ ≤ C * energyScale ρ * (ρ * (U.card * 27) * (L / k) ^ 3) := by gcongr
      _ = _ := by ring
  have hE : ∀ w : Legs n (2 ^ p - 1), (∀ b ∈ U, 2 * (27 * C + 2) * (ρ * (L / k) ^ 3) <
      (Finset.univ.filter fun i => boxOf L k (w i 0) = b).card) →
        1 / T / 2 ^ q * (energyScale ρ * ((27 * C + 2) * (ρ * (L / k) ^ 3 * U.card))) ≤
          slabSum T p q (fun X => 1 * energyScale ρ * (boxCount L k (boxNear 1 U) X : ℝ)) w ∨
        (27 * C + 2) * (ρ * (L / k) ^ 3 * U.card) ≤
          visitCount L U {l : Fin (2 ^ (p - q) + 1) → Space | IsLong (L / k / 7) l} w := by
    intro w hw
    refine many_event hL0 hT0 hu.le hqp U w ?_
    have h2 := le_boxCount_of_many (X := fun i => w i 0) hw
    linarith
  constructor
  swap
  · let A := ρ * (L/k)^3 * U.card
    have hA : 0 ≤ A := by unfold A; positivity
    refine mean_sq hv hL0 hT0 (fun _ => Nat.cast_nonneg _)
      (measurable_slabSum T p q hW.measurable) (fun w => ?_) ?_ ?_ hX' hY'
    · let R := (boxCount L k U (fun i => w i 0) : ℝ) / 2
      have hr : 0 ≤ R := by unfold R; positivity
      rcases many_event hL0 hT0 hu.le hqp U w (R := R)
        (by unfold R; linarith) with hh|hh
      · left
        refine le_trans ?_ hh
        change R ≤ _
        rw [← mul_assoc]
        exact le_mul_of_one_le_left hr hτ1
      exact .inr hh
    · calc 1/T/2^q * (C * energyScale ρ * (ρ * (boxNear 1 U).card * (L/k)^3))
          ≤ 1/T/2^q * (energyScale ρ * (27*C*A)) := mul_le_mul_of_nonneg_left hR hτ.le
        _ ≤ _ := by
          rw [← mul_assoc]
          exact (mul_le_mul_of_nonneg_right hτ2 (by positivity : 0 ≤ 27*C*A)).trans
            (by change 2*(27*C*A) ≤ 2*(27*C+2)*A; linarith)
    · change 1*A ≤ 2*(27*C+2)*A
      exact mul_le_mul_of_nonneg_right (by linarith) hA
  have hsum := many_numeric hC.le (by positivity : 0 ≤ ρ * (L / k) ^ 3 * U.card) hτ.le hτ1 hR
  have hmark := gridMean_event_le hv.measurable hL0 hT0 (measurable_slabSum T p q hW.measurable)
    (mul_nonneg zero_le_two (Real.exp_pos _).le) (mul_nonneg zero_le_two (Real.exp_pos _).le)
    hE hX' hY'
  refine le_of_eq_of_le ?_ (hmark.trans (ENNReal.ofReal_le_ofReal hsum))
  exact congrArg (gridMean v L T m) (funext fun w => by congr)

end Bulk.CountBound

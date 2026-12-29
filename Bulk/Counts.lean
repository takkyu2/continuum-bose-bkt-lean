-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.Matter

public import Bulk.LocalRequirement
public import Bulk.ArmDefs
import Bulk.Slab
import Bulk.FieldBoundScale
import Bulk.CountBoundMany
import Bulk.CountBoundFew
import Bulk.CountBoundRotate

/-!
# Particle numbers at a fixed time

Lemma 7.2 at one time of the grid: in most boxes the number of particles is of the order of its mean.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk

variable [ThermalWindow] [Regime]

/-- A common minimum period at a fixed spatial scale, independent of density and temperature. -/
noncomputable def boxLength (K : ℝ) : ℝ := max 1 (Real.sqrt (1024 * K / energyUnit))

theorem boxLength_ge (K : ℝ) : 1 ≤ boxLength K := le_max_left _ _

theorem boxLength_pos (K : ℝ) : 0 < boxLength K := one_pos.trans_le (boxLength_ge K)

open Classical in
/-- **Counts.** The probability that all boxes in `U` contain too many particles at the time `a`, or
that all contain too few. -/
theorem exists_count_bounds :
    ∃ c C α K₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < α ∧ 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∃ ρ₁ : ℝ, 0 < ρ₁ ∧
      ∀ ρ T, 0 < ρ → 1 / ρ < ρ₁ → IsLow ρ T → ∀ q, 4 * Real.exp (-(α*ρ)) ≤ q →
        ∀ (L : ℝ) (m n k : ℕ) (U : Finset (Fin 3 → ZMod k)), boxLength K ≤ L → ∀ gas : Matter ρ m, ρ * L ^ 3 / 2 ≤ n →
          (n : ℝ) ≤ 2 * ρ * L ^ 3 → 0 < k → K ≤ (L / k) ^ 2 * energyScale ρ →
          (L / k) ^ 2 * energyScale ρ ≤ 4 * K → ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ a : Fin (2 ^ p - 1 + 1),
            gridMean gas.core L T m (fun w : Legs n (2 ^ p - 1) => if ∀ b ∈ U, C * (ρ * (L / k) ^ 3) <
                (Finset.univ.filter fun i => boxOf L k (w i a) = b).card then 1 else 0) ≤
              ENNReal.ofReal (q ^ U.card) ∧
            gridMean gas.core L T m (fun w : Legs n (2 ^ p - 1) => if ∀ b ∈ U,
                (Finset.univ.filter fun i => boxOf L k (w i a) = b).card < c * (ρ * (L / k) ^ 3)
                  then 1 else 0) ≤ ENNReal.ofReal (q ^ U.card) := by
  have hunit := energyUnit_pos
  obtain ⟨C, K₁, ρ₁, hC, hK₁, hρ₁, hmany⟩ := CountBound.exists_many_bound
  obtain ⟨c, c', K₂, ρ₂, hc, hc', hK₂, hρ₂, hfew⟩ := CountBound.exists_few_bound
  refine ⟨c, C, min 1 c', max (max K₁ K₂) energyUnit, hc, hC, lt_min one_pos hc',
    hK₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun K hK =>
      ⟨min (1 / (energyUnit * 1)) (min ρ₁ ρ₂), by positivity, fun ρ T hρ hρ' hT q hq' => ?_⟩⟩
  have hKa : K₁ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hKb : K₂ ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hKu : energyScale ρ ≤ K := (le_max_right _ _).trans hK
  have hq := lt_of_lt_of_le (by positivity) hq'
  have hpay : Real.log (4 / q) ≤ min 1 c' * ρ := by
    rw [Real.log_div (by norm_num) hq.ne']
    have ht := Real.log_le_log (by positivity) hq'
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at ht
    linarith
  have hKc : Real.log (4 / q) / 1 ≤ ρ := by
    rw [div_one]
    exact hpay.trans ((mul_le_mul_of_nonneg_right (min_le_left _ _) hρ.le).trans_eq (one_mul _))
  have hKd : Real.log (4 / q) / c' ≤ ρ :=
    (div_le_iff₀' hc').mpr (hpay.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le))
  obtain ⟨hu, -, huρ⟩ := FieldBound.low_facts hρ (hρ'.trans_le (min_le_left _ _)) hT
  have hmany' := hmany ρ T hρ
    (hρ'.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hT
  have hfew' := hfew ρ T hρ
    (hρ'.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hT
  intro L m n k U hL hm hn hn' hk hs hs'
  let v := hm.core
  have hv : IsRepulsive v := hm.rep hρ
  change max 1 √(1024 * K / energyScale ρ) ≤ L at hL
  have hLa : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := one_pos.trans_le hLa
  have hT0 : 0 < T := hT.1
  have hkL : L / k ≤ L / 16 := by
    have h1 := (Real.sqrt_le_iff.1 ((le_max_right _ _).trans hL)).2
    rw [div_le_iff₀ hu] at h1
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    refine le_of_mul_le_mul_right ?_ hu
    linarith
  rcases U.eq_empty_or_nonempty with rfl | hU
  · refine ⟨0, fun p _ a => ?_⟩
    have h1 := gridMean_one hv hL0 hT0 m n (2 ^ p - 1)
    simp [h1, v]
  have hM : ρ * U.card ≤ ρ * (L / k) ^ 3 * U.card := by
    have h1 := show 1 ≤ (L / k)^2 from le_of_mul_le_mul_right ((one_mul _).le.trans (hKu.trans hs)) hu
    have ha : 0 < L/k := div_pos hL0 (by exact_mod_cast hk)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hρ.le
      (one_le_pow₀ (by nlinarith only [ha,h1] : 1 ≤ L/k))) (by positivity)
  have hn4 : (n : ℝ) ≤ 4 * ρ * L ^ 3 := hn'.trans (by gcongr; norm_num)
  obtain ⟨p₁, h₁⟩ := hmany' L m n k U hLa hm hn4 hk (hKa.trans hs) hU
  obtain ⟨p₂, h₂⟩ := hfew' L m n k U hLa hm hn hn' hk (hKb.trans hs) hkL hU
  have hcard : 1 ≤ U.card := hU.card_pos
  refine ⟨max p₁ p₂, fun p hp a => ⟨?_, ?_⟩⟩
  · have h := (h₁ p ((le_max_left _ _).trans hp)).1.trans (ENNReal.ofReal_le_ofReal
      ((by rw [one_mul] : _ = 4 * Real.exp (-(1 * (ρ * (L / k) ^ 3 * U.card)))).trans_le
        (CountBound.four_mul_exp_le_pow one_pos hq hKc hcard hM)))
    have e := CountBound.gridMean_count_rotate hv hL0 hT0 m (n := n) U
      (P := fun x => C * (ρ * (L / k) ^ 3) < x) measurableSet_Ioi a
    refine le_of_eq_of_le (Eq.trans ?_ (e.trans ?_)) h <;>
      exact congrArg (gridMean v L T m) (funext fun w => by congr)
  · have h := (h₂ p ((le_max_right _ _).trans hp)).trans (ENNReal.ofReal_le_ofReal
      (CountBound.four_mul_exp_le_pow hc' hq hKd hcard hM))
    have e := CountBound.gridMean_count_rotate hv hL0 hT0 m (n := n) U
      (P := fun x => x < c * (ρ * (L / k) ^ 3)) measurableSet_Iio a
    refine le_of_eq_of_le (Eq.trans ?_ (e.trans ?_)) h <;>
      exact congrArg (gridMean v L T m) (funext fun w => by congr)

end Bulk

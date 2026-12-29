-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.Model
import Bulk.LegsBasic
import BoseGas2D.Gas.LoopChain
import Bulk.Unfold
public import Bulk.Ratio
import Bulk.ChainSums
public import Bulk.GasLimit

/-!
# The high-temperature side of the transition

The loop sums are used with the one-leg Jensen estimate for even potentials of finite range.
-/

public section

open BoseGas2D.Gas

namespace Bulk

open MeasureTheory
open scoped ENNReal Nat

private theorem gridPart_eq {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (m j n : ℕ) : gridPart v L T m j n = torusPart v L T m j n :=
  part_planeLegs_eq v hv.measurable hL (by positivity) m j n

/-- The second moment of the winding on the time grid. -/
private theorem gridSecond_le {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {L T C c : ℝ} (hL : 0 < L)
    (hT : 0 < T) (hC : 0 < C) (m j n : ℕ)
    (hr : ∀ k, 1 ≤ k → k ≤ n → torusPart v L T m j (n - k) ≤
      ENNReal.ofReal (C * Real.exp (-c * k)) * torusPart v L T m j n) :
    gridSecond v L T m j n ≤ ENNReal.ofReal (n * C * L ^ 3 * ∑ k ∈ Finset.Icc 1 n,
      Real.exp (-c * k) * ∑' u : Fin 3 → ℤ, (u 0 : ℝ) ^ 2 * heat (k * (1 / T)) (period L u)) *
        gridPart v L T m j n := by
  have hh : (0 : ℝ) < 1 / T / (j + 1) := by positivity
  have hS0 : ∀ k : ℕ, 0 ≤ ∑' u : Fin 3 → ℤ, (u 0 : ℝ) ^ 2 * heat (k * (1 / T)) (period L u) :=
    fun k => tsum_nonneg fun u => mul_nonneg (sq_nonneg _) (heat_nonneg (by positivity) _)
  have hterm : ∀ k ∈ Finset.Icc 1 n, loopSecond (planeLegs L j)
      (liftKernel L (1 / T / (j + 1))) (fun u => (u 0 : ℝ)) k * gridPart v L T m j (n - k) ≤
      ENNReal.ofReal (C * L ^ 3 * (Real.exp (-c * k) * ∑' u : Fin 3 → ℤ,
        (u 0 : ℝ) ^ 2 * heat (k * (1 / T)) (period L u))) * gridPart v L T m j n := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.1 hk
    have hkb : (0 : ℝ) < k * (1 / T) := by
      have : (0 : ℝ) < k := by exact_mod_cast hk1
      positivity
    rw [loopSecond_planeLegs hL (by positivity) j k hk1,
      ← ENNReal.ofReal_tsum_of_nonneg
        (fun u => mul_nonneg (sq_nonneg _) (heat_nonneg hkb.le _)) (summable_sq_mul_heat hL hkb),
      ← ENNReal.ofReal_mul (by positivity), gridPart_eq hv hL hT, gridPart_eq hv hL hT]
    refine (mul_le_mul' le_rfl (hr k hk1 hkn)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hS0 k))]
    congr 2; ring
  have hw := winding_le_sum_loop (ν := planeLegs L j) (E := legEnergy v L (1 / T / (j + 1)) m)
    (Mu := liftKernel L (1 / T / (j + 1))) (measurable_liftKernel L _ j)
    (fun u : Fin 3 → ℤ => (u 0 : ℝ)) (measurable_legEnergy hv.measurable L _ m j)
    (legEnergy_nonneg v L hh.le m) (legEnergy_comm v L _ m) n
  have hfac : (n ! : ℝ≥0∞)⁻¹ * (n ! : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _)
  calc gridSecond v L T m j n
      ≤ (n ! : ℝ≥0∞)⁻¹ * (n ! * (n * ∑ k ∈ Finset.Icc 1 n, loopSecond (planeLegs L j)
          (liftKernel L (1 / T / (j + 1))) (fun u => (u 0 : ℝ)) k * gridPart v L T m j (n - k))) :=
        mul_le_mul' le_rfl hw
    _ = n * ∑ k ∈ Finset.Icc 1 n, loopSecond (planeLegs L j)
          (liftKernel L (1 / T / (j + 1))) (fun u => (u 0 : ℝ)) k * gridPart v L T m j (n - k) := by
        rw [← mul_assoc, hfac, one_mul]
    _ ≤ n * ∑ k ∈ Finset.Icc 1 n, ENNReal.ofReal (C * L ^ 3 * (Real.exp (-c * k) *
          ∑' u : Fin 3 → ℤ, (u 0 : ℝ) ^ 2 * heat (k * (1 / T)) (period L u))) *
            gridPart v L T m j n := mul_le_mul' le_rfl (Finset.sum_le_sum hterm)
    _ = _ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
          (fun k _ => mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (hS0 k))),
          ← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_natCast n,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 2; ring

/-- The one-particle density matrix on the time grid. -/
private theorem gridOpen_le {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {L T C c : ℝ} (hL : 0 < L)
    (hT : 0 < T) (hC : 0 < C) (m j n : ℕ) (x z : Space)
    (hr : ∀ k, 1 ≤ k → k ≤ n + 1 → torusPart v L T m j (n + 1 - k) ≤
      ENNReal.ofReal (C * Real.exp (-c * k)) * torusPart v L T m j (n + 1)) :
    gridOpen v L T m j n x (x + z) ≤ ENNReal.ofReal (C * ∑ k ∈ Finset.range (n + 1),
      Real.exp (-c * (k + 1 : ℕ)) * periodicHeat L ((k + 1) * (1 / T)) z) *
        gridPart v L T m j (n + 1) := by
  have hh : (0 : ℝ) < 1 / T / (j + 1) := by positivity
  have hP0 : ∀ k : ℕ, 0 ≤ periodicHeat L ((k + 1) * (1 / T)) z := fun k =>
    tsum_nonneg fun u => heat_nonneg (by positivity) _
  have hterm : ∀ k ∈ Finset.range (n + 1), openChain (planeLegs L j)
      (fun w w' => ∑' u, liftKernel L (1 / T / (j + 1)) u w w') (startLegs x j)
      (endWeight L (1 / T / (j + 1)) (x + z)) k * gridPart v L T m j (n - k) ≤
      ENNReal.ofReal (C * (Real.exp (-c * (k + 1 : ℕ)) * periodicHeat L ((k + 1) * (1 / T)) z)) *
        gridPart v L T m j (n + 1) := by
    intro k hk
    have hkn : k + 1 ≤ n + 1 := Finset.mem_range.1 hk
    rw [openChain_planeLegs hL (by positivity) j k x (x + z), add_sub_cancel_left,
      gridPart_eq hv hL hT, gridPart_eq hv hL hT]
    have h1 := hr (k + 1) (by omega) hkn
    rw [Nat.add_sub_add_right] at h1
    refine (mul_le_mul' le_rfl h1).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hP0 k)]
    congr 2; ring
  have hw := open_le_sum_chain (ν := planeLegs L j) (E := legEnergy v L (1 / T / (j + 1)) m)
    (M := fun w w' => ∑' u, liftKernel L (1 / T / (j + 1)) u w w')
    (measurable_tsum_liftKernel L (1 / T / (j + 1)) j)
    (measurable_legEnergy hv.measurable L _ m j)
    (legEnergy_nonneg v L hh.le m) (legEnergy_comm v L _ m) (startLegs x j)
    (measurable_endWeight L (1 / T / (j + 1)) (x + z) j) n
  have hfac : (n ! : ℝ≥0∞)⁻¹ * (n ! : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _)
  calc gridOpen v L T m j n x (x + z)
      ≤ (n ! : ℝ≥0∞)⁻¹ * (n ! * ∑ k ∈ Finset.range (n + 1), openChain (planeLegs L j)
          (fun w w' => ∑' u, liftKernel L (1 / T / (j + 1)) u w w') (startLegs x j)
          (endWeight L (1 / T / (j + 1)) (x + z)) k * gridPart v L T m j (n - k)) :=
        mul_le_mul' le_rfl hw
    _ = ∑ k ∈ Finset.range (n + 1), openChain (planeLegs L j)
          (fun w w' => ∑' u, liftKernel L (1 / T / (j + 1)) u w w') (startLegs x j)
          (endWeight L (1 / T / (j + 1)) (x + z)) k * gridPart v L T m j (n - k) := by
        rw [← mul_assoc, hfac, one_mul]
    _ ≤ _ := Finset.sum_le_sum hterm
    _ = _ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
          (fun k _ => mul_nonneg hC.le (mul_nonneg (Real.exp_pos _).le (hP0 k))), ← Finset.mul_sum]

variable {v : Space → ℝ≥0∞}

/-- Only positive lengths need a ratio estimate. The output is linear in its prefactor. -/
theorem high_linear {T c : ℝ} (hTpos : 0 < T) (hc : 0 < c) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ v : Space → ℝ≥0∞, IsRepulsive v → ∀ C : ℝ, 0 < C →
      ∀ (n : ℕ) (L : ℝ), 1 ≤ L →
      (∀ m j k : ℕ, 1 ≤ k → k ≤ n + 1 →
        torusPart v L T m j (n + 1 - k) ≤ ENNReal.ofReal (C * Real.exp (-c * k)) *
          torusPart v L T m j (n + 1)) →
        0 < (partitionFunction v L T (n + 1) 0).re ∧
        0 ≤ superfluidFraction v L T (n + 1) ∧
        superfluidFraction v L T (n + 1) ≤ C * A * Real.exp (-a * L) ∧
        ∀ x z : Space, (densityMatrix v L T n x (x + z)).im = 0 ∧
          0 ≤ (densityMatrix v L T n x (x + z)).re ∧
          (densityMatrix v L T n x (x + z)).re ≤ C * A * Real.exp (-a * torusNorm L z) := by
  have hb : (0 : ℝ) < 1 / T := by positivity
  obtain ⟨C₁, c₁, hC₁, hc₁, hchain⟩ := exists_chain_sum_le hb hc
  obtain ⟨C₂, c₂, hC₂, hc₂, hwind⟩ := exists_winding_sum_le hb hc
  refine ⟨C₁ + T / 2 * C₂, min c₁ c₂, by positivity, lt_min hc₁ hc₂,
    fun v hv C hC n L hL1 hr' => ?_⟩
  have hLpos : 0 < L := one_pos.trans_le hL1
  rw [show C * (C₁ + T / 2 * C₂) = C * C₁ + T / 2 * C * C₂ by ring]
  have hlow : ∀ m j r : ℕ, 1 ≤ r → j + 1 = 2 * r →
      ENNReal.ofReal (1 / C) ≤ gridPart v L T m j (n + 1) := by
    intro m j r hr1 hj
    have h2 := (hr' m j) (n + 1) (by omega) le_rfl
    rw [Nat.sub_self, torusPart, part_zero] at h2
    rw [gridPart_eq hv hLpos hTpos]
    calc ENNReal.ofReal (1 / C) = ENNReal.ofReal (1 / C) * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal (1 / C) * (ENNReal.ofReal (C * Real.exp (-c * (n + 1 : ℕ))) *
            torusPart v L T m j (n + 1)) := mul_le_mul' le_rfl h2
      _ = ENNReal.ofReal (Real.exp (-c * (n + 1 : ℕ))) * torusPart v L T m j (n + 1) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp
      _ ≤ 1 * torusPart v L T m j (n + 1) := by
          refine mul_le_mul' (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)) le_rfl
          have : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
          nlinarith
      _ = _ := one_mul _
  have hS0 : ∀ k : ℕ, 0 ≤ ∑' u : Fin 3 → ℤ, (u 0 : ℝ) ^ 2 * heat (k * (1 / T)) (period L u) :=
    fun k => tsum_nonneg fun u => mul_nonneg (sq_nonneg _) (heat_nonneg (by positivity) _)
  have hB : 0 ≤ ((n + 1 : ℕ) : ℝ) * C * L ^ 3 * ∑ k ∈ Finset.Icc 1 (n + 1), Real.exp (-c * k) *
      ∑' u : Fin 3 → ℤ, (u 0 : ℝ) ^ 2 * heat (k * (1 / T)) (period L u) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (Real.exp_pos _).le (hS0 k))
  have hsf := superfluidFraction_le_of_grid hv hLpos hTpos (n + 1) (one_div_pos.2 hC) hB hlow
    (fun m j r hr1 hj => gridSecond_le hv hLpos hTpos hC m j (n + 1) (hr' m j))
  refine ⟨hsf.1, hsf.2.1, hsf.2.2.trans ?_, fun x z => ?_⟩
  · have hw := hwind L (n + 1) hL1
    have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc L ^ 2 * T / (2 * ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) * C * L ^ 3 *
          ∑ k ∈ Finset.Icc 1 (n + 1), Real.exp (-c * k) *
            ∑' u : Fin 3 → ℤ, (u 0 : ℝ) ^ 2 * heat (k * (1 / T)) (period L u))
        = T / 2 * C * (L ^ 5 * ∑ k ∈ Finset.Icc 1 (n + 1), Real.exp (-c * k) *
            ∑' u : Fin 3 → ℤ, (u 0 : ℝ) ^ 2 * heat (k * (1 / T)) (period L u)) := by
          field_simp
      _ ≤ T / 2 * C * (C₂ * Real.exp (-c₂ * L)) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ (C * C₁ + T / 2 * C * C₂) * Real.exp (-min c₁ c₂ * L) := by
          have he : Real.exp (-c₂ * L) ≤ Real.exp (-min c₁ c₂ * L) :=
            Real.exp_le_exp.2 (by nlinarith [min_le_right c₁ c₂])
          rw [← mul_assoc]
          refine mul_le_mul ?_ he (Real.exp_pos _).le (by positivity)
          nlinarith [mul_pos hC hC₁]
  · have hB0 : 0 ≤ C * ∑ k ∈ Finset.range (n + 1),
        Real.exp (-c * (k + 1 : ℕ)) * periodicHeat L ((k + 1) * (1 / T)) z :=
      mul_nonneg hC.le (Finset.sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le
        (tsum_nonneg fun u => heat_nonneg (by positivity) _))
    have hd := densityMatrix_le_of_grid hv hLpos hTpos n x (x + z) (one_div_pos.2 hC) hB0 hlow
      (fun m j r hr1 hj => gridOpen_le hv hLpos hTpos hC m j n x z (hr' m j))
    refine ⟨hd.1, hd.2.1, hd.2.2.trans ?_⟩
    have ht0 : 0 ≤ torusNorm L z := Real.iInf_nonneg fun u => norm_nonneg _
    calc C * ∑ k ∈ Finset.range (n + 1),
          Real.exp (-c * (k + 1 : ℕ)) * periodicHeat L ((k + 1) * (1 / T)) z
        ≤ C * (C₁ * Real.exp (-c₁ * torusNorm L z)) :=
          mul_le_mul_of_nonneg_left (hchain L n z hL1) hC.le
      _ ≤ (C * C₁ + T / 2 * C * C₂) * Real.exp (-min c₁ c₂ * torusNorm L z) := by
          have he : Real.exp (-c₁ * torusNorm L z) ≤ Real.exp (-min c₁ c₂ * torusNorm L z) :=
            Real.exp_le_exp.2 (by nlinarith [min_le_left c₁ c₂])
          rw [← mul_assoc]
          refine mul_le_mul ?_ he (Real.exp_pos _).le (by positivity)
          have : 0 < T / 2 * C * C₂ := by positivity
          linarith


/-- The winding and open path conclusions from a geometric bound on all canonical ratios. -/
theorem high_of_ratio (hv : IsRepulsive v) {ρ T R C c L₀ : ℝ} (hL₀ : 1 ≤ L₀) (hTpos : 0 < T) (hC : 0 < C) (hc : 0 < c)
    (hratio : ∀ L, L₀ ≤ L → ∀ m j N : ℕ, (N : ℝ) ≤ R * ρ * L ^ 3 → ∀ k ≤ N,
      torusPart v L T m j (N - k) ≤ ENNReal.ofReal (C * Real.exp (-c * k)) *
        torusPart v L T m j N) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ((n + 1 : ℕ) : ℝ) ≤ R * ρ * L ^ 3 →
        0 < (partitionFunction v L T (n + 1) 0).re ∧
        0 ≤ superfluidFraction v L T (n + 1) ∧
        superfluidFraction v L T (n + 1) ≤ C * Real.exp (-c * L) ∧
        ∀ x z : Space, (densityMatrix v L T n x (x + z)).im = 0 ∧
          0 ≤ (densityMatrix v L T n x (x + z)).re ∧
          (densityMatrix v L T n x (x + z)).re ≤ C * Real.exp (-c * torusNorm L z) := by
  obtain ⟨A,a,hA,ha,h⟩ := high_linear hTpos hc
  refine ⟨C*A,a,by positivity,ha,fun n L hL hn => ?_⟩
  exact h v hv C hC n L (hL₀.trans hL) (fun m j k _ hk => hratio L hL m j _ hn k hk)

/-- Explicit high-temperature criterion, uniform throughout an entire density range. -/
theorem high_finite (hv : IsRepulsive v) {ρ T R : ℝ} (hρ : 0 < ρ) (hTpos : 0 < T) (hR : 0 < R)
    (hq : insertionCost v ρ T R < 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (L : ℝ), 1 ≤ L → ((n + 1 : ℕ) : ℝ) ≤ R * ρ * L ^ 3 →
        0 < (partitionFunction v L T (n + 1) 0).re ∧
        0 ≤ superfluidFraction v L T (n + 1) ∧
        superfluidFraction v L T (n + 1) ≤ C * Real.exp (-c * L) ∧
        ∀ x z : Space, (densityMatrix v L T n x (x + z)).im = 0 ∧
          0 ≤ (densityMatrix v L T n x (x + z)).re ∧
          (densityMatrix v L T n x (x + z)).re ≤ C * Real.exp (-c * torusNorm L z) := by
  let C : ℝ := 1
  have hC : 0 < C := one_pos
  let c := -Real.log (insertionCost v ρ T R)
  have hc : 0 < c := neg_pos.mpr (Real.log_neg (cost_pos (v := v) hρ hTpos hR) hq)
  refine high_of_ratio hv le_rfl hTpos hC hc fun L hL m j N hn k hk => ?_
  dsimp only [C, c]
  rw [one_mul, neg_neg, mul_comm (Real.log _) _, Real.exp_nat_mul,
    Real.exp_log (cost_pos (v := v) hρ hTpos hR)]
  exact ratio_many hv hρ (one_pos.trans_le hL) hTpos hR m j N hn k hk

end Bulk

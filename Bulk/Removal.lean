-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.Matter

public import Bulk.LocalRequirement
public import Bulk.LowDefs
import Bulk.FieldBound
import Bulk.RemovalShift
import Bulk.RemovalStep
import Bulk.RemovalScale
import Bulk.RemovalCrowd
import Bulk.RemovalUpper

/-!
# Removal of particles

Removing a suitable number of particles lowers the free energy by at least a multiple of `u` per
particle. This takes the place of the strong subadditivity of the entropy in the proof of Proposition 7.1.
-/

public section

open scoped ENNReal

namespace Bulk

variable [ThermalWindow] [Regime]

namespace Removal

/-- The exponents of the last step. `x` is the number of particles that are taken away, before it is
rounded, and `s` the energy scale in units of the temperature. -/
theorem removal_exponents {Z Z' δ E μ c s x r : ℝ} (hZ : 0 < Z) (hδE : 1 ≤ 3 * (δ * E))
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hμ : μ = c / 4 * s * x) (hx : 4 ≤ x) (hr : x - 1 ≤ r) (hZ' : 0 ≤ Z')
    (h : Real.exp (4 * (δ * E)) * Z ≤
      Real.exp (δ * E) * Z + Real.exp (μ - c * s * r + δ * E) * Z') :
    Z ≤ Real.exp (-(c / 2) * s * x) * Z' := by
  have h1 : 2 ≤ Real.exp (3 * (δ * E)) := by linarith [Real.add_one_le_exp (3 * (δ * E))]
  have h2 : Real.exp (4 * (δ * E)) = Real.exp (δ * E) * Real.exp (3 * (δ * E)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2, Real.exp_add (μ - c * s * r)] at h
  have he := Real.exp_pos (δ * E)
  have h3 : Real.exp (δ * E) * 2 * Z ≤ Real.exp (δ * E) * Real.exp (3 * (δ * E)) * Z := by gcongr
  have h4 : Real.exp (δ * E) * Z ≤ Real.exp (δ * E) * (Real.exp (μ - c * s * r) * Z') := by linarith
  refine (le_of_mul_le_mul_left h4 he).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hZ')
  have h5 : c * s * (x - 1) ≤ c * s * r := by gcongr
  have h6 : 0 ≤ c * s * (x - 4) := mul_nonneg (mul_nonneg hc hs) (by linarith)
  rw [hμ]
  linarith

end Removal

open Removal in

/-- **Removal.** Taking away a small fraction `η` of the mean number of particles of one box lowers the
free energy by at least the order `u` for every particle. -/
theorem exists_removal_bound : ∃ c : ℝ, 0 < c ∧
    ∀ η, 0 < η → η ≤ 1 / 8 → ∃ K ρ₁ : ℝ, 1 ≤ K ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → 1 / ρ < ρ₁ → IsLow ρ T → ∀ (L : ℝ) (m n k : ℕ), 1 ≤ L → ∀ gas : Matter ρ m, ρ * L ^ 3 / 4 ≤ n →
        (n : ℝ) ≤ 4 * ρ * L ^ 3 → 0 < k → K ≤ (L / k) ^ 2 * energyScale ρ → L / k ≤ L / 16 →
          fieldTrace gas.core L T m n 0 ≤
            Real.exp (-c * energyScale ρ / T * (η * ρ * (L / k) ^ 3)) *
              fieldTrace gas.core L T m (n - ⌊η * ρ * (L / k) ^ 3⌋₊) 0 := by
  have hunit := energyUnit_pos
  obtain ⟨c, hc, hc1, hupper⟩ := exists_upper_bound
  refine ⟨c / 2, by positivity, fun η hη hη8 => ?_⟩
  obtain ⟨H, K₁, ρa, hH, hK₁, hρa, hcrowd⟩ := exists_enough
  set ε := c * η / (8 * H) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]
    nlinarith
  set δ := ε / 32 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨K₂, ρb, hK₂, hρb, hupper⟩ := hupper δ hδ0
  refine ⟨max (max (max K₁ energyUnit) K₂) (max (4 / η) (1 / (3 * δ))), min (1 / (energyUnit * 1)) (min ρa ρb),
    le_max_of_le_left (le_max_of_le_left (le_max_of_le_left hK₁)), by positivity, fun ρ T hρ hρ1 hT => ?_⟩
  simp only [lt_min_iff] at hρ1
  obtain ⟨hu, hTu, huρ⟩ := low_facts le_rfl hρ hρ1.1 hT
  rw [one_mul] at huρ
  have hT0 : 0 < T := hT.1
  have hcrowd := hcrowd ρ T hρ hρ1.2.1 hT
  have hupper := hupper ρ T hρ hρ1.2.2 hT
  intro L m n k hL hm hn1 hn2 hk hK _
  let v := hm.core
  have hv : IsRepulsive v := hm.rep hρ
  have hL0 : 0 < L := one_pos.trans_le hL
  have hne : NeZero k := ⟨hk.ne'⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set u := energyScale ρ with hudef
  set A := (L / k) ^ 3 with hA
  have hA0 : 0 < A := by positivity
  have hAL : A = L ^ 3 / k ^ 3 := by rw [hA, div_pow]
  have hAL' : A ≤ L ^ 3 := by
    rw [hAL]
    exact div_le_self (by positivity) (one_le_pow₀ hk1)
  simp only [max_le_iff] at hK
  obtain ⟨⟨⟨hKa, hKu⟩, hKb⟩, hKc, hKd⟩ := hK
  have ha1 : 1 ≤ L/k := by
    have hsq : 1 ≤ (L/k)^2 := side_one hKu
    nlinarith [div_pos hL0 hk0]
  have hρA : (L/k)^2 * u ≤ ρ * A := by
    rw [mul_comm]
    exact mul_le_mul huρ (pow_le_pow_right₀ ha1 (by decide : 2 ≤ 3)) (by positivity) (by positivity)
  have hx : 4 ≤ η * ρ * A := by
    have h1 := hKc.trans hρA
    rw [div_le_iff₀ hη] at h1
    linarith
  set E := u / T * (ρ * A) with hE
  have hEδ : 1 ≤ 3 * (δ * E) := by
    have h1 := hKd.trans hρA
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : ρ * A ≤ E := le_mul_of_one_le_left (by positivity) ((one_le_div hT0).2 hTu)
    have h3 : ρ * A * (3 * δ) ≤ E * (3 * δ) := by gcongr
    linarith
  have hfl : (⌊η * ρ * A⌋₊ : ℝ) ≤ η * ρ * A := Nat.floor_le (by positivity)
  have hr8 : (⌊η * ρ * A⌋₊ : ℝ) ≤ ρ * A / 8 := by
    refine hfl.trans ?_
    have := mul_le_mul_of_nonneg_right hη8 (by positivity : 0 ≤ ρ * A)
    linarith
  have hrn : ⌊η * ρ * A⌋₊ ≤ n := by
    have h1 : ρ * A ≤ ρ * L ^ 3 := by gcongr
    have h2 : 0 ≤ ρ * L ^ 3 := by positivity
    have h3 : (⌊η * ρ * A⌋₊ : ℝ) ≤ n := by linarith
    exact_mod_cast h3
  -- the lower bound
  have hlow := hcrowd L m n k hL hm hn1 hn2 hKa ε hε0.le
  -- the upper bound
  have hup := hupper L (c / 4 * u * (η * ρ * A)) m n k ⌊η * ρ * A⌋₊ hL hm hn2
    hKb (by positivity) hr8 hrn
  have hμ : 2 * ε * u * (H * (ρ * A)) = c / 4 * u * (η * ρ * A) := by
    rw [hε]; field_simp; ring
  change Real.exp (ε * (u / T * (ρ * A / 8))) * fieldTrace v L T m n 0 ≤
    fieldTrace v L T m n (fun X => 2 * ε * u * (H * (ρ * A)) *
      if ρ * A / 8 ≤ boxCount L k {0} X then 1 else 0) at hlow
  rw [hμ] at hlow
  have h := hlow.trans hup
  have hZ : ∀ j, 0 < fieldTrace v L T m j 0 := fun j =>
    fieldTrace_pos hv.measurable hL0 hT0 m j (isPotential_const L j 0)
  have h1 : ε * (u / T * (ρ * A / 8)) = 4 * (δ * E) := by rw [hδ, hE]; ring
  rw [h1] at h
  have h2 := removal_exponents (hZ n) hEδ hc.le (by positivity : 0 ≤ u / T)
    (by ring) hx (by linarith [Nat.lt_floor_add_one (η * ρ * A)]) (hZ _).le h
  rwa [← mul_div_assoc] at h2

end Bulk

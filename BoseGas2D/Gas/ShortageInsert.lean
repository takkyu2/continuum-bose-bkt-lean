-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the high-density unit disk project on Lean 4.36.0.
module

public import BoseGas2D.Gas.ShortagePotential
public import BoseGas2D.Gas.ShortageOrbital
import BoseGas2D.Gas.ShortageProduct
import Gas.PacketEnergy

/-!
# Shortage: particles in the central quarters

In the central quarters of the boxes there is room for a small fraction of the mean number of particles,
at a small cost for every particle, when the other particles keep away from the central halves.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Shortage

variable [ThermalWindow]

open Unfold

theorem boxCount_le_of_injective (L : ℝ) {k i n : ℕ} (B : Finset (Fin 2 → ZMod k))
    {e : Fin i → Fin n} (he : Function.Injective e) (X : Fin n → Plane) :
    boxCount L k B (fun a => X (e a)) ≤ boxCount L k B X := by
  classical
  unfold boxCount
  refine Finset.card_le_card_of_injOn e (fun a ha => ?_) he.injOn
  have ha := (Finset.mem_filter.1 ha).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩

/-- **Particles in the central quarters** of the boxes of `B`. -/
theorem exists_insert_bound : ∃ C ρ₁ : ℝ, 0 < C ∧ 0 < ρ₁ ∧
    ∀ ρ, 0 < ρ → 1 / ρ < ρ₁ → ∀ (L q η t : ℝ) (m l i k : ℕ) [NeZero k] (B : Finset (Fin 2 → ZMod k))
      (D₂ : Set Plane), 0 < L → 0 < t → 0 ≤ q → 0 ≤ η → η ≤ 1 → B.Nonempty →
        256 * energyUnit ≤ (L / k) ^ 2 * energyScale ρ → (i : ℝ) ≤ η * (ρ * (B.card * (L / k) ^ 2)) →
        (∀ x ∈ D₂, boxOf L (k * 24) x ∉ window B 6 17) →
          boseRegion L l D₂ (fun X => energy (disk ρ) L m X - q * boxCount L k B X) t ≤
            ENNReal.ofReal (Real.exp (t * (i * (C * (1 / (L / k) ^ 2 + η * energyScale ρ)))) *
              boseTrace L (i + l) (fun X => energy (disk ρ) L m X - q * boxCount L k B X) t) := by
  obtain ⟨C₀, hC₀, horb⟩ := exists_orbital
  refine ⟨C₀ + 2, 1, by positivity, one_pos,
    fun ρ hρ _ L q η t m l i k _ B D₂ hL ht hq hη _ hB hs hi hD => ?_⟩
  let v := disk ρ
  have hv : IsRepulsive v := Disk.repulsive hρ
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hB0 : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hs0 : 0 < L / k := by positivity
  have hside : 1 < L / k / 8 := by
    have hl := side_large hs
    nlinarith
  obtain ⟨f, hf, hfs⟩ := horb L k B hL hB
  set A := B.card * (L / k) ^ 2 with hA
  have hA0 : 0 < A := mul_pos hB0 (pow_pos hs0 2)
  have hiA : 144 / A * i ≤ 144 * η * ρ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hA0]
    linarith
  let Ψ := packet f i
  have hΨD (X : Fin i → Plane) (hX : Ψ X ≠ 0) (j : Fin i) : f (X j) ≠ 0 :=
    fun hj => hX (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  have hE : formEnergy L (energy v L m) Ψ ≤
      i * ((C₀ + 2) * (1 / (L / k) ^ 2 + η * energyScale ρ)) := by
    refine (packet_cost hρ hL m hf i).trans ?_
    have h1 : ((i : ℝ) - 1) / 2 * (1 / ρ * (144 / A) * Real.pi) ≤ 288 * η := by
      calc
        _ ≤ (i : ℝ) / 2 * (1 / ρ * (144 / A) * 4) := by
          have := Real.pi_pos
          refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left Real.pi_le_four (by positivity)
        _ = 2 / ρ * (144 / A * i) := by ring
        _ ≤ 2 / ρ * (144 * η * ρ) := by gcongr
        _ = _ := by field_simp; ring
    rw [mul_div_assoc, mul_assoc (i : ℝ), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h2 : 0 ≤ 1 / (L / k) ^ 2 := by positivity
    rw [show C₀ / (L / k) ^ 2 = C₀ * (1 / (L / k) ^ 2) by ring, energyScale]
    have hu := energyUnit_ge
    have hηu := mul_le_mul_of_nonneg_left hu hη
    have hup : 0 ≤ η * energyUnit := by linarith
    nlinarith [mul_nonneg hC₀.le hup]
  have hU : ∀ n, IsPotential L fun X : Fin n → Plane => energy v L m X - q * boxCount L k B X :=
    fun n => isPotential_sub (isPotential_energy hv.measurable L m n)
      (isPotential_const_mul (isPotential_boxCount hL k B n) q)
  have hwin : ∀ x, f x ≠ 0 → boxOf L (k * 24) x ∈ window B 6 17 := fun x hx => by
    have h1 := (mem_window L x).1 (hfs x hx)
    exact (mem_window L x).2 ⟨h1.1, fun j => by have := h1.2 j; omega⟩
  refine boseRegion_le_insert hL finSumFinEquiv (hU _) (isPotential_energy hv.measurable L m i)
    (hU _) ht (D₁ := {x | boxOf L (k * 24) x ∈ window B 6 17})
    (Set.disjoint_left.2 fun x hx hx' => hD x hx' hx) (packet_tame hf i)
    (packet_period hf i) (packet_symm f) (packet_norm hL hf i) hE
    (fun X hX a => hwin _ (hΨD X hX a)) fun X hX hY => ?_
  have h3 : energy v L m X =
      energy v L m (fun a : Fin i => X (finSumFinEquiv (Sum.inl a))) +
      energy v L m (fun a : Fin l => X (finSumFinEquiv (Sum.inr a))) := by
    rw [← energy_comp_equiv v L m finSumFinEquiv X]
    refine energy_groups v L m fun a a' => Disk.range_disk ρ _ ?_
    by_contra hle
    refine hD _ (hY a') ?_
    have h4 := mem_window_of_dist (r := 3) (y := X (finSumFinEquiv (Sum.inr a'))) (by norm_num)
      (by norm_num) hL (hfs _ (hΨD _ hX a)) ?_
    · simpa using h4
    · rw [← torusNorm_neg, neg_sub]
      refine lt_of_le_of_lt (not_lt.1 hle) (hside.trans_le (le_of_eq ?_))
      push_cast
      field_simp
      norm_num
  have h4 : (boxCount L k B fun a : Fin l => X (finSumFinEquiv (Sum.inr a))) ≤ boxCount L k B X :=
    boxCount_le_of_injective L B (finSumFinEquiv.injective.comp Sum.inr_injective) X
  have h5 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 h4) hq
  rw [h3]
  linarith

end BoseGas2D.Gas.Shortage

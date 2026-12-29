-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.ShortageBoxes
public import Bulk.LegsBasic

/-!
# Shortage: potentials

The interaction and the counts of particles are admitted potentials. The interaction of two groups of
particles is at least the sum of the interactions of the groups.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.Shortage

open Unfold

/-! ### Admitted potentials -/

theorem isPotential_const (L : ℝ) (n : ℕ) (c : ℝ) : IsPotential L fun _ : Fin n → Space => c :=
  ⟨measurable_const, ⟨|c|, fun _ => le_rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩

theorem isPotential_sub {L : ℝ} {n : ℕ} {U W : (Fin n → Space) → ℝ} (hU : IsPotential L U)
    (hW : IsPotential L W) : IsPotential L fun X => U X - W X where
  measurable := hU.measurable.sub hW.measurable
  bounded := by
    obtain ⟨B, hB⟩ := hU.bounded
    obtain ⟨B', hB'⟩ := hW.bounded
    exact ⟨B + B', fun X => (abs_sub _ _).trans (add_le_add (hB X) (hB' X))⟩
  periodic := fun X u => by simp only [hU.periodic X u, hW.periodic X u]
  symm := fun π X => by simp only [hU.symm π X, hW.symm π X]

theorem isPotential_const_mul {L : ℝ} {n : ℕ} {U : (Fin n → Space) → ℝ} (hU : IsPotential L U)
    (c : ℝ) : IsPotential L fun X => c * U X where
  measurable := hU.measurable.const_mul c
  bounded := by
    obtain ⟨B, hB⟩ := hU.bounded
    refine ⟨|c| * B, fun X => ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB X) (abs_nonneg c)
  periodic := fun X u => by simp only [hU.periodic X u]
  symm := fun π X => by simp only [hU.symm π X]

/-- The number of particles with a property. -/
theorem isPotential_count (L : ℝ) {n : ℕ} {P : Fin n → (Fin n → Space) → Prop}
    [∀ X, DecidablePred fun i => P i X] (hm : ∀ i, MeasurableSet {X | P i X})
    (hp : ∀ i (X : Fin n → Space) (u : Fin n → Fin 3 → ℤ),
      P i (fun i => X i + period L (u i)) ↔ P i X)
    (hs : ∀ i (X : Fin n → Space) (π : Equiv.Perm (Fin n)), P i (X ∘ π) ↔ P (π i) X) :
    IsPotential L fun X => ((Finset.univ.filter fun i => P i X).card : ℝ) where
  measurable := by
    simp_rw [← Finset.sum_boole]
    exact Finset.measurable_fun_sum _ fun i _ =>
      Measurable.ite (hm i) measurable_const measurable_const
  bounded := by
    refine ⟨n, fun X => ?_⟩
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  periodic := fun X u => by simp only [hp]
  symm := fun π X => by
    simp only [hs]
    exact_mod_cast Finset.card_equiv π fun i => by simp

theorem isPotential_boxCount {L : ℝ} (hL : 0 < L) (k : ℕ) (B : Finset (Fin 3 → ZMod k)) (n : ℕ) :
    IsPotential L fun X : Fin n → Space => (boxCount L k B X : ℝ) := by
  unfold boxCount
  refine isPotential_count L (fun i => ?_) (fun i X u => ?_) fun i X π => Iff.rfl
  · exact (measurableSet_boxOf L k (B : Set (Fin 3 → ZMod k))).preimage (measurable_pi_apply i)
  · rw [boxOf_add_period hL]

theorem measurableSet_boxCore (L : ℝ) (k : ℕ) : MeasurableSet (boxCore L k) := by
  have h : boxCore L k =
      ⋂ i, (fun x : Space => Int.fract (x i * k / L)) ⁻¹' Icc (1 / 6 : ℝ) (5 / 6) := by
    ext x; simp only [boxCore, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (measurable_fract.comp (by fun_prop))

theorem mem_boxCore_add_period {L : ℝ} (hL : 0 < L) (k : ℕ) (x : Space) (u : Fin 3 → ℤ) :
    x + period L u ∈ boxCore L k ↔ x ∈ boxCore L k := by
  have h : ∀ i, Int.fract ((x + period L u) i * k / L) = Int.fract (x i * k / L) := fun i => by
    have h : (x + period L u) i * k / L = x i * k / L + ((u i * k : ℤ) : ℝ) := by
      rw [PiLp.add_apply, period_apply]
      push_cast
      field_simp
    rw [h, Int.fract_add_intCast]
  exact forall_congr' fun i => by rw [h]

theorem isPotential_coreCount {L : ℝ} (hL : 0 < L) (k : ℕ) (B : Finset (Fin 3 → ZMod k)) (n : ℕ) :
    IsPotential L fun X : Fin n → Space => (coreCount L k B X : ℝ) := by
  classical
  unfold coreCount
  refine isPotential_count L (fun i => ?_) (fun i X u => ?_) fun i X π => Iff.rfl
  · exact ((measurableSet_boxOf L k (B : Set (Fin 3 → ZMod k))).inter
      (measurableSet_boxCore L k)).preimage (measurable_pi_apply i)
  · rw [boxOf_add_period hL, mem_boxCore_add_period hL]

/-! ### The interaction -/

section Energy

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ)

theorem energy_comp_equiv (e : κ ≃ ι) (X : ι → Space) :
    energy v L m (X ∘ e) = energy v L m X := by
  unfold energy
  congr 1
  refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
  simp only [Function.comp_apply, e.injective.eq_iff]

theorem energy_periodic : IsPeriodic L (energy v L m : (ι → Space) → ℝ) := fun X u => by
  have h : ∀ i j, X i + period L (u i) - (X j + period L (u j)) =
      X i - X j + period L (u i - u j) := fun i j => by
    rw [sub_eq_add_neg (u i), period_add, period_neg]; abel
  simp only [energy, h, Unfold.pairValue_add_period]

theorem energy_le (X : ι → Space) :
    energy v L m X ≤ 2⁻¹ * ∑ _i : ι, ∑ _j : ι, (m : ℝ) := by
  unfold energy
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    (by norm_num)
  split_ifs
  · exact Nat.cast_nonneg m
  · refine (ENNReal.toReal_mono (ENNReal.natCast_ne_top m) (min_le_right _ _)).trans ?_
    simp

theorem energy_add_le (X : ι ⊕ κ → Space) :
    energy v L m (X ∘ Sum.inl) + energy v L m (X ∘ Sum.inr) ≤ energy v L m X := by
  unfold energy
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Fintype.sum_sum_type]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun i _ => ?_)
  · rw [Fintype.sum_sum_type]
    simp only [Function.comp_apply, Sum.inl.injEq, reduceCtorEq, ite_false]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  · rw [Fintype.sum_sum_type]
    simp only [Function.comp_apply, Sum.inr.injEq, reduceCtorEq, ite_false]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

/-- The interaction of the first two of three groups of particles. -/
theorem energy_split_le {n₀ n₁ n₂ n : ℕ} (σ : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (X : Fin n → Space) :
    energy v L m (fun a => X (σ (Sum.inl a))) + energy v L m (fun a => X (σ (Sum.inr (Sum.inl a)))) ≤
      energy v L m X := by
  have h1 := energy_add_le v L m (X ∘ σ)
  have h2 := energy_add_le v L m ((X ∘ σ) ∘ Sum.inr)
  have h3 := energy_nonneg v L m (((X ∘ σ) ∘ Sum.inr) ∘ Sum.inr)
  rw [energy_comp_equiv] at h1
  have h4 : energy v L m (fun a => X (σ (Sum.inl a))) = energy v L m ((X ∘ σ) ∘ Sum.inl) := rfl
  have h5 : energy v L m (fun a => X (σ (Sum.inr (Sum.inl a)))) =
    energy v L m (((X ∘ σ) ∘ Sum.inr) ∘ Sum.inl) := rfl
  rw [h4, h5]
  linarith

end Energy

theorem isPotential_energy {v : Space → ℝ≥0∞} (hv : Measurable v) (L : ℝ) (m n : ℕ) :
    IsPotential L (energy v L m : (Fin n → Space) → ℝ) where
  measurable := measurable_energy hv L m
  bounded := ⟨_, fun X => by rw [abs_of_nonneg (energy_nonneg v L m X)]; exact energy_le v L m X⟩
  periodic := energy_periodic v L m
  symm := fun π X => energy_comp_equiv v L m π X

end Bulk.Shortage

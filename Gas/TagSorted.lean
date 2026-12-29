-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Adapted from LoopGasSplit for a marked permutation observable, 2026.
module

public import Gas.Marker
public import Gas.CycleInsert
import all Gas.CycleSplit
import BoseGas2D.Gas.LoopGas
import BoseGas2D.Gas.LoopGasSplit
import BoseGas2D.Gas.CycleSum

/-! # The cycle law of a fixed label, with the factorials of the canonical ensemble -/

@[expose] public section
noncomputable section

open MeasureTheory Equiv
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Tag

theorem sort (F : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ι → Perm ι → ℝ≥0∞)
    (hF : ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
      (a : ι) (π : Perm ι), F κ (e a) (e.permCongr π) = F ι a π) (n : ℕ) :
    ((n+1 : ℕ) : ℝ≥0∞) * (((n+1)! : ℝ≥0∞)⁻¹ * ∑ π, F (Fin (n+1)) 0 π) =
      ∑ j ∈ Finset.range (n+1), ((n-j)! : ℝ≥0∞)⁻¹ * ∑ σ : Perm (Fin (n-j)),
        F (Fin (j+1) ⊕ Fin (n-j)) (Sum.inl 0) (sumCongr (finRotate (j+1)) σ) := by
  rw [sum_perm_by_cycle F hF, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [nsmul_eq_mul, ← factorial_mul_descFactorial_cast
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  ring

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {M : S → S → ℝ≥0∞} {E : S → S → ℝ}

def sector (ν : Measure S) (M : S → S → ℝ≥0∞) (E : S → S → ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (π : Perm ι) : ℝ≥0∞ :=
  ∫⁻ w : ι → S, links M π w * ENNReal.ofReal (Real.exp (-pairSum E w))
    ∂(Measure.pi fun _ => ν)

theorem sector_map {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (π : Perm ι) : sector ν M E (e.permCongr π) = sector ν M E π :=
  lintegral_links_permCongr (G := fun _ _ _ w => ENNReal.ofReal (Real.exp (-pairSum E w)))
    (fun _ _ _ _ _ _ e w => by rw [pairSum_comp]) e π

theorem sector_sum (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (k r : ℕ) :
    (r ! : ℝ≥0∞)⁻¹ * ∑ σ : Perm (Fin r), sector ν M E (sumCongr (finRotate k) σ) =
      Disk.cycleTerm ν M E r k := by
  let G := fun (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → S) =>
    ENNReal.ofReal (Real.exp (-pairSum E w))
  have hGm : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Measurable (G ι) :=
    fun _ _ _ => ((measurable_pairSum hE).neg.exp).ennreal_ofReal
  have hmeas : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (π : Perm ι),
      Measurable fun w : ι → S => links M π w * G ι w := fun ι _ _ π =>
    (measurable_links hM π).mul (hGm ι)
  have hterm : ∀ k r : ℕ, ∑ σ : Equiv.Perm (Fin r), ∫⁻ w : Fin k ⊕ Fin r → S,
        links M (Equiv.sumCongr (finRotate k) σ) w * G (Fin k ⊕ Fin r) w
          ∂(Measure.pi fun _ => ν) =
      ∫⁻ v : Fin r → S, (∑ σ : Equiv.Perm (Fin r), links M σ v) *
          ∫⁻ u : Fin k → S, links M (finRotate k) u * G (Fin k ⊕ Fin r) (Sum.elim u v)
            ∂(Measure.pi fun _ => ν) ∂(Measure.pi fun _ => ν) := by
    intro k r
    have hel : Measurable fun p : (Fin r → S) × (Fin k → S) => (Sum.elim p.2 p.1 : _ → S) := by
      refine measurable_pi_iff.2 fun i => ?_
      cases i with
      | inl i => exact (measurable_pi_apply i).comp measurable_snd
      | inr i => exact (measurable_pi_apply i).comp measurable_fst
    have hin : Measurable fun p : (Fin r → S) × (Fin k → S) =>
        links M (finRotate k) p.2 * G (Fin k ⊕ Fin r) (Sum.elim p.2 p.1) :=
      ((measurable_links hM _).comp measurable_snd).mul ((hGm _).comp hel)
    have hin' : Measurable fun v : Fin r → S => ∫⁻ u : Fin k → S, links M (finRotate k) u *
        G (Fin k ⊕ Fin r) (Sum.elim u v) ∂(Measure.pi fun _ => ν) := hin.lintegral_prod_right'
    have hin2 : ∀ σ : Equiv.Perm (Fin r), Measurable fun v : Fin r → S => links M σ v *
        ∫⁻ u : Fin k → S, links M (finRotate k) u * G (Fin k ⊕ Fin r) (Sum.elim u v)
          ∂(Measure.pi fun _ => ν) := fun σ => (measurable_links hM σ).mul hin'
    simp_rw [Finset.sum_mul]
    rw [lintegral_finsetSum _ fun σ _ => hin2 σ]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [lintegral_sum_type (hmeas _ _)]
    refine lintegral_congr fun v => ?_
    have hin3 : Measurable fun u : Fin k → S => links M (finRotate k) u *
        G (Fin k ⊕ Fin r) (Sum.elim u v) := hin.comp measurable_prodMk_left
    rw [← lintegral_const_mul _ hin3]
    refine lintegral_congr fun u => ?_
    rw [links_sumCongr]
    ring
  exact congrArg ((r ! : ℝ≥0∞)⁻¹ * ·) (hterm k r)

/-- Exact identity, including permutations fixing the tagged particle. -/
theorem sorted (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (n : ℕ) (f : ℕ → ℝ≥0∞) :
    ((n+1 : ℕ) : ℝ≥0∞) * (((n+1)! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin (n+1)),
      f (orbit π 0).card * sector ν M E π) =
      ∑ j ∈ Finset.range (n+1), f (j+1) * Disk.cycleTerm ν M E (n-j) (j+1) := by
  let F := fun (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι) (π : Perm ι) =>
    f (orbit π a).card * sector ν M E π
  have hf : ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
      (a : ι) (π : Perm ι), F κ (e a) (e.permCongr π) = F ι a π := by
    intro ι κ _ _ _ _ e a π
    unfold F
    rw [relabel,Finset.card_map,sector_map]
  refine (sort F hf n).trans (Finset.sum_congr rfl fun j _ => ?_)
  unfold F
  simp_rw [card_block,← Finset.mul_sum]
  rw [mul_left_comm,sector_sum hM hE]

end BoseGas2D.Gas.Tag

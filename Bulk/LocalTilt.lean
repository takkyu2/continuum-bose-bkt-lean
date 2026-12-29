-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the average of threshold indicators on three-dimensional boxes.
module

public import Bulk.LocalCharges

/-! # Average the field before applying the trace bound -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal


open Removal

lemma one_box {v : Space → ℝ≥0∞} (hv : Measurable v) {L t : ℝ} (hL : 0 < L) (ht : 0 < t)
    (m n : ℕ) {k : ℕ} [NeZero k] (a M : ℝ) :
    boseTrace L n (fun X => energy v L m X - (a / (k:ℝ)^3) * count L M k X) t ≤
      boseTrace L n (fun X => energy v L m X - a * test L M (0 : Fin 3 → ZMod k) X) t := by
  have hE := isPotential_energy hv L m n
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have hcard : (Fintype.card (Fin 3 → ZMod k) : ℝ) = k ^ 3 := by simp [ZMod.card]
  have hU : ∀ b : Fin 3 → ZMod k, IsPotential L
      fun X : Fin n → Space => energy v L m X - a * test L M b X := fun b =>
    isPotential_sub hE (isPotential_const_mul (test_pot (n:=n) hL M b) a)
  have h1 := boseTrace_convex hL hU ht (θ := fun _ => ((k : ℝ) ^ 3)⁻¹) (fun _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; field_simp)
  have h2 : ∀ b : Fin 3 → ZMod k,
      boseTrace L n (fun X => energy v L m X - a * test L M b X) t =
        boseTrace L n (fun X => energy v L m X - a * test L M (0 : Fin 3 → ZMod k) X) t := fun b => by
    rw [← boseTrace_translate hL (hU 0) ht (toZero L b)]
    congr 1
    funext X
    rw [test,test,boxCount_translate hL]
    congr 1
    exact (energy_translate v L m X _).symm
  simp only [h2] at h1
  have hZ := boseTrace_pos hL (hU 0) ht
  rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast (_ ^ _) (Fintype.card _),
    ← Real.rpow_mul hZ.le, hcard, inv_mul_cancel₀ (by positivity), Real.rpow_one] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1
  funext X
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hcard]
  unfold count
  field_simp

end Bulk.Local

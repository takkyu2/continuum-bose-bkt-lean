-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the high-density unit disk project on Lean 4.36.0.
module

public import BoseGas2D.Gas.ShortagePotential
import BoseGas2D.Gas.TrialBasic
import Gas.Continuum

/-!
# Shortage: several insertions and removals, and a weak field

The bounds for one step are repeated, and the field bound is used for a small multiple of the field.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Shortage

theorem fieldTrace_pos {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n : ℕ) : 0 < fieldTrace v L T m n 0 :=
  boseTrace_pos hL (isPotential_sub (isPotential_energy hv L m n) (isPotential_const L n 0))
    (one_div_pos.2 hT)

/-- Several removals. -/
theorem removal_iterate {Z : ℕ → ℝ} {a M N : ℝ} {n r : ℕ} (hn : M ≤ n)
    (h : ∀ n' : ℕ, M ≤ n' → (n' : ℝ) ≤ N → Z n' ≤ Real.exp a * Z (n' - r)) :
    ∀ j : ℕ, ((n + j * r : ℕ) : ℝ) ≤ N → Z (n + j * r) ≤ Real.exp (a * j) * Z n := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := h (n + (j + 1) * r) (hn.trans (by exact_mod_cast Nat.le_add_right _ _)) hj
    have h2 : n + (j + 1) * r - r = n + j * r := by
      rw [add_mul, one_mul, ← add_assoc, Nat.add_sub_cancel]
    rw [h2] at h1
    have h3 : ((n + j * r : ℕ) : ℝ) ≤ N := le_trans
      (by exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right r (Nat.le_succ j)) n) hj
    calc _ ≤ Real.exp a * Z (n + j * r) := h1
      _ ≤ Real.exp a * (Real.exp (a * j) * Z n) :=
          mul_le_mul_of_nonneg_left (ih h3) (Real.exp_pos _).le
      _ = _ := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring

/-- A small multiple of a field, by convexity. -/
theorem weak_field_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n : ℕ) {W : (Fin n → Plane) → ℝ} (hW : IsPotential L W) {E ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (h : fieldTrace v L T m n W ≤ Real.exp E * fieldTrace v L T m n 0) :
    boseTrace L n (fun X => energy v L m X - ε * W X) (1 / T) ≤
      Real.exp (ε * E) * fieldTrace v L T m n 0 := by
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hE := isPotential_energy hv L m n
  have hZ := fieldTrace_pos hv hL hT m n
  have key := boseTrace_convex hL (α := Fin 2)
    (U := ![fun X => energy v L m X - (0 : (Fin n → Plane) → ℝ) X, fun X => energy v L m X - W X])
    (fun a => by
      fin_cases a
      · exact isPotential_sub hE (isPotential_const L n 0)
      · exact isPotential_sub hE hW) ht (θ := ![1 - ε, ε])
    (fun a => by
      fin_cases a
      · exact sub_nonneg.2 h1
      · exact h0) (by simp)
  rw [Fin.prod_univ_two] at key
  have h2 : (fun X : Fin n → Plane => ∑ a : Fin 2, (![1 - ε, ε] : Fin 2 → ℝ) a *
      (![fun X => energy v L m X - (0 : (Fin n → Plane) → ℝ) X, fun X => energy v L m X - W X] :
        Fin 2 → (Fin n → Plane) → ℝ) a X) = fun X => energy v L m X - ε * W X := by
    funext X
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    ring
  rw [h2] at key
  have key' : boseTrace L n (fun X => energy v L m X - ε * W X) (1 / T) ≤
      fieldTrace v L T m n 0 ^ (1 - ε) * fieldTrace v L T m n W ^ ε := key
  have hW0 : 0 ≤ fieldTrace v L T m n W := (boseTrace_pos hL (isPotential_sub hE hW) ht).le
  refine key'.trans ?_
  calc _ ≤ fieldTrace v L T m n 0 ^ (1 - ε) * (Real.exp E * fieldTrace v L T m n 0) ^ ε := by
        gcongr
    _ = Real.exp (ε * E) * (fieldTrace v L T m n 0 ^ (1 - ε) * fieldTrace v L T m n 0 ^ ε) := by
        rw [Real.mul_rpow (Real.exp_pos _).le hZ.le, ← Real.exp_mul, mul_comm E ε]
        ring
    _ = _ := by rw [← Real.rpow_add hZ, sub_add_cancel, Real.rpow_one]

end BoseGas2D.Gas.Shortage

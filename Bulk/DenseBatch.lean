module

public import Bulk.DenseBlock

/-! # Particle insertion with one remainder, uniformly in the height -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

lemma batch (hv : IsRepulsive v) (hT : 0 < T) (hL : 0 < L) (hbox : 1 ≤ L)
    (hu : 0 < u) (htu : T ≤ u) (ht : thermal (max T 1) ≤ u)
    {z ε : ℝ} (h4 : 4 ≤ z) (hb : 10321920*u^7 ≤ z) (hb' : traceUnit^2 * 4096 * u ≤ z)
    (hs : strength v ≤ 16/z^4) (hε : 0 < ε) (he : z ≤ ε * z^4)
    (m : ℕ) (hn : (n:ℝ) ≤ 8*z^4*L^3) (i : ℕ) (hi : i ≤ n) :
    fieldTrace v L T m (n - i) 0 ≤
      Real.exp (256/T*i + ε*z^4/T) * fieldTrace v L T m n 0 := by
  have hz : 0 < z := by linarith
  let Z := fun j => fieldTrace v L T m j 0
  have hZ : ∀ j, 0 < Z j := Soft.canonical_pos hv.measurable hL hT m
  have step (j k : ℕ) (hj : j ≤ n) (hk : 1 ≤ k) (hkz : (k:ℝ) ≤ z) (hkj : k ≤ j) :
      Z (j - k) ≤ Real.exp (131 / T * k + z/T) * Z j :=
    block hv hT hL hbox hu htu ht (by linarith) hb hb' hs hk hkz m hkj
      ((Nat.cast_le.mpr hj).trans hn)
  change Z (n - i) ≤ _ * Z n
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi0 : i = 0
    · subst i
      simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, zero_add]
      exact le_mul_of_one_le_left (hZ n).le (Real.one_le_exp (by positivity))
    by_cases hiz : (i : ℝ) ≤ z
    · refine (step n i le_rfl (by omega) hiz hi).trans ?_
      have ha : z ≤ ε * z^4 := he
      have := hZ n
      gcongr <;> norm_num
    · let k := ⌊z⌋₊
      have hkz : (k : ℝ) ≤ z := Nat.floor_le hz.le
      have hrk : z < (k : ℝ) + 1 := Nat.lt_floor_add_one z
      have hk : 1 ≤ k := Nat.le_floor (by push_cast; linarith)
      have hki : k < i := Nat.cast_lt.mp (hkz.trans_lt (not_le.mp hiz))
      have h3 := step (n - (i - k)) k (Nat.sub_le _ _) hk hkz (by omega)
      rw [show n - (i - k) - k = n - i by omega] at h3
      refine (h3.trans (mul_le_mul_of_nonneg_left (ih (i - k) (by omega) (by omega))
        (Real.exp_pos _).le)).trans ?_
      rw [← mul_assoc, ← Real.exp_add, Nat.cast_sub hki.le]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hZ n).le
      field_simp
      linarith

end Bulk.Dense

module

public import Bulk.FugacitySteps

/-! # One small ratio suppresses the whole long tail at a later density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fugacity

open Filter Topology Finset AddOne
variable {Z : ℕ → ℝ} {k n m N B i : ℕ} {V δ q x z a C D : ℝ}

lemma ratio_cap (hz : ∀ i, 0 < Z i) (hm : m ≤ n)
    (h : ∀ j, m ≤ j → j < n → step Z j ≤ z) :
    Z m / Z n ≤ z^(n-m) := by
  have hh := block_cap (z:=z) hz (Nat.sub_le n m)
  rw [Nat.sub_sub_self hm] at hh
  exact hh fun i hi => h _ (by omega) (by omega)

lemma stretch (hs : slow Z δ (n+k+1)) (hδ : 0 ≤ δ)
    (h : step Z n ≤ z) (hk : k*δ ≤ q-z)
    (i : ℕ) (hl : n ≤ i) (hu : i < n+k+1) : step Z i ≤ q := by
  have hh := climb hs hl hu
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : i-n ≤ k) :
    ((i-n:ℕ):ℝ) ≤ k) hδ
  linarith

lemma tail (hz : ∀ i, 0 < Z i) (hq : 0 < q) (ha : 0 ≤ a)
    (hs : ∀ j, j < n+1 → step Z j ≤ Real.exp a)
    (hu : ∀ j, n ≤ j → j < n+k+1 → step Z j ≤ q)
    (hi : i < n+k+1) :
    Z (n+k-i) / Z (n+k+1) ≤ q^(i+1) +
      Real.exp (a * ((n+1:ℕ):ℝ) + Real.log q * k) := by
  rcases lt_or_ge i k with h | h
  · refine le_add_of_le_of_nonneg ?_ (Real.exp_pos _).le
    have hh := ratio_cap (z:=q) hz (by omega : n+k-i ≤ n+k+1)
      (fun j hj ht => hu _ (by omega) ht)
    rwa [show n+k+1-(n+k-i) = i+1 by omega] at hh
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have h₀ := ratio_cap (z:=Real.exp a) hz (by omega : n+k-i ≤ n+1)
      (fun j _ hj => hs j hj)
    have h₁ := ratio_cap (z:=q) hz (by omega : n+1 ≤ n+k+1)
      (fun j hj ht => hu _ (by omega) ht)
    rw [show n+k+1-(n+1) = k by omega] at h₁
    have h₂ := h₀.trans (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr ha) (Nat.sub_le _ _))
    rw [Real.exp_add,mul_comm a,mul_comm (Real.log q),Real.exp_nat_mul,
      Real.exp_nat_mul,Real.exp_log hq]
    refine le_trans ?_ (mul_le_mul h₂ h₁ (div_nonneg (hz _).le (hz _).le) (by positivity))
    exact le_of_eq (by field_simp [(hz _).ne'])

end Bulk.Fugacity

module

public import Mathlib

/-! # From a mesoscopic bound to a single particle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.AddOne

open Filter Topology
variable {Z : ℕ → ℝ} {k n m : ℕ} {δ x a C T : ℝ}

def step (Z : ℕ → ℝ) (n : ℕ) := Z n / Z (n+1)

def slow (Z : ℕ → ℝ) (δ : ℝ) (m : ℕ) :=
  ∀ i : ℕ, i+2 ≤ m → step Z (i+1) ≤ step Z i + δ

lemma climb (hs : slow Z δ m) (h : n ≤ k) (hk : k+1 ≤ m) :
    step Z k ≤ step Z n + ((k-n:ℕ):ℝ)*δ := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hstep := hs j hk
    have ht := ih (by omega)
    rw [show j+1-n = j-n+1 by omega,Nat.cast_add_one]
    linarith

lemma left (hz : ∀ i, 0 < Z i) (n : ℕ) (hk : 0 < k)
    (h : ∀ j, j < k → step Z (n+j) < Real.exp x) :
    Z n < Real.exp (x*k) * Z (n+k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hx := (div_lt_iff₀ (hz _)).mp (h k (Nat.lt_succ_self _))
    rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add,mul_assoc]
    rw [← Nat.add_assoc]
    rcases k.eq_zero_or_pos with h0 | hp
    · subst k
      simpa using hx
    exact (ih hp (fun j hj => h j (by omega))).trans
      (mul_lt_mul_of_pos_left hx (Real.exp_pos _))

lemma right (hz : ∀ i, 0 < Z i) (n : ℕ) (hk : 0 < k)
    (h : ∀ j, j < k → Real.exp x < step Z (n+j)) :
    Real.exp (x*k) * Z (n+k) < Z n := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hx := (lt_div_iff₀ (hz _)).mp (h k (Nat.lt_succ_self _))
    rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add,mul_assoc,← Nat.add_assoc]
    rcases k.eq_zero_or_pos with h0 | hp
    · subst k
      simpa using hx
    exact (mul_lt_mul_of_pos_left hx (Real.exp_pos _)).trans
      (ih hp (fun j hj => h j (by omega)))

lemma future (hz : ∀ i, 0 < Z i) (hk : 0 < k) (hδ : 0 ≤ δ)
    (hs : slow Z δ (n+k)) (h : Real.exp (x*k) * Z (n+k) ≤ Z n) :
    Real.exp x ≤ step Z n + k*δ := by
  by_contra! ht
  refine h.not_gt (left hz n hk (x:=x) ?_)
  intro j hj
  refine lt_of_le_of_lt ((climb hs (k:=n+j) (n:=n) (by omega) (by omega)).trans ?_) ht
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hδ)

lemma past (hz : ∀ i, 0 < Z i) (hk : 0 < k) (hδ : 0 ≤ δ) (hkn : k ≤ n+1)
    (hs : slow Z δ (n+1)) (h : Z (n+1-k) ≤ Real.exp (x*k) * Z (n+1)) :
    step Z n ≤ Real.exp x + k*δ := by
  by_contra! ht
  have hx := right (x:=x) hz (n+1-k) hk
  rw [Nat.sub_add_cancel hkn] at hx
  refine h.not_gt (hx ?_)
  intro j hj
  have hy := climb hs (k:=n) (n:=n+1-k+j) (by omega) le_rfl
  have he := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by omega : n-(n+1-k+j) ≤ k) : ((n-(n+1-k+j):ℕ):ℝ) ≤ k) hδ
  linarith

end Bulk.AddOne

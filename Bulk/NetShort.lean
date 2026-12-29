module

public import Bulk.NetPins

/-! # A short level large enough to suppress ancestor failures -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {b m j k K J d : ℕ} {a p q : ℝ}


lemma square_two (d : ℕ) (hd : 4 ≤ d) : d^2 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ 2 d]
    nlinarith

lemma short_level (hb : 1 ≤ b) (hj : (12*b)*(3*b) ≤ j) (hk : j ≤ 3*k) :
    ∃ d ≤ k, vol b d ≤ (2:ℝ)^j ∧ 2*j ≤ 2^d := by
  let d := j/(3*b)
  have hu : 12*b ≤ d := (Nat.le_div_iff_mul_le (by omega)).mpr hj
  have hl : d*(3*b) ≤ j := Nat.div_mul_le_self _ _
  have hd : d ≤ k := by nlinarith
  refine ⟨d,hd,?_,?_⟩
  · have h1 : (b:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
    unfold vol
    refine (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) h1 3) d).trans ?_
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by linarith)
  · have hl' : j < (d+1)*(3*b) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self d)
    refine le_trans ?_ (square_two d (by omega))
    have h1 : (d+1)*(3*b) ≤ (2*d)*(3*b) := Nat.mul_le_mul_right _ (by omega)
    nlinarith [Nat.mul_le_mul_left d hu]

lemma small_capacity (hj : J ≤ j) (hv : vol b d ≤ (2:ℝ)^j) :
    cap b (2^(6*J)) d ≤ 32*((2:ℝ)^j)^7 := by
  have h : (2:ℝ)^(6*J) ≤ 2^(6*j) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold cap
  push_cast
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (mul_le_mul h hv (by unfold vol;positivity) (by positivity)).trans ?_
  rw [← pow_add,← pow_mul]
  exact le_of_eq (by congr 1;omega)

end Bulk.Net

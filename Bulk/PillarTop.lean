module

public import Bulk.PillarScale
public import Bulk.NetPlan

/-! # The secondary loss beats the number of comparison boxes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net

open Block Wire Classical Filter

variable {b m j k K J t : ℕ} {a p q w : ℝ}

lemma top_cost (ht : 42*b+1 ≤ t) (hq : 0 ≤ q) (hq' : q ≤ 1/2) :
    vol b (14*t) * q^(2^(8*t)) ≤ q := by
  have h1 : 42*b*t + 1 ≤ 2^(8*t) := by
    have he : t < 2^t := Nat.lt_two_pow_self
    have h : (42*b+1)*t ≤ 2^t * 2^t :=
      Nat.mul_le_mul (ht.trans he.le) he.le
    rw [← pow_add,add_mul,one_mul] at h
    exact le_trans (show 42*b*t+1 ≤ 2^(t+t) by omega)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : vol b (14*t) ≤ (2:ℝ)^(42*b*t) := by
    have h : (b:ℝ) ≤ 2^b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
    rw [vol,← pow_mul]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h _).trans ?_
    rw [← pow_mul,show b*(3*(14*t)) = 42*b*t by ring]
  have h3 := pow_le_pow_of_le_one hq (show q ≤ 1 by linarith) h1
  rw [pow_succ] at h3
  refine le_trans (mul_le_mul h2 h3 (by positivity) (by positivity)) ?_
  rw [← mul_assoc,← mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity)
    (by linarith : 2*q ≤ 1)) hq).trans (by simp)

end Bulk.Net

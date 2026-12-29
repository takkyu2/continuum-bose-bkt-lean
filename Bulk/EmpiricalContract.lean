module

public import Bulk.EmpiricalMove

/-! # Exponential estimates from finitely many changes of particle number -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Empirical

open Finset Filter Topology Fugacity Tag
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L V D x y z a b c ε η r s : ℝ} {N n m j k i : ℕ}

lemma contract (f : ℕ → ℝ) (hr : 0 ≤ r) (hm : f m ≤ 1)
    (h : ∀ j, j < m → f j ≤ r*f (j+1)) : f 0 ≤ r^m := by
  induction m generalizing f with
  | zero => simpa using hm
  | succ m ih =>
    have hu : f 1 ≤ r^m := by
      have ht : ∀ j, j < m → f (j+1) ≤ r*f (j+1+1) := fun j hj => h _ (by omega)
      exact ih (fun j => f (j+1)) hm ht
    rw [pow_succ']
    exact (h _ (Nat.succ_pos m)).trans (mul_le_mul_of_nonneg_left hu hr)

lemma two_sides (hv : IsRepulsive v) (hL : 0 < L) (hV : 0 < V)
    (hη : 0 < η) (hy : η < y) (hr : 0 ≤ r)
    (hl : y-2*η ≤ (y-η)*r) (hu : y+η ≤ (y+2*η)*r)
    (hm : (m:ℝ)*k ≤ η*V) (hk : m*k < N)
    (h : ∀ M : ℕ, 1 ≤ M → |(M:ℝ) - N| ≤ (m:ℝ)*k →
      compareAt v L M k ((y-η)*V) ((y+η)*V)) :
    low v L k N ((y-3*η)*V) ≤ r^m ∧ high v L k N ((y+3*η)*V) ≤ r^m := by
  have h₀ : 0 < y := hη.trans hy
  constructor
  · let f := fun j : ℕ => low v L k (N+j*k) ((y-3*η)*V+j*k)
    have hf : f 0 = low v L k N ((y-3*η)*V) := by simp [f]
    rw [← hf]
    refine contract f hr (low_bound hv hL) fun j hj => ?_
    have hj' : (j+1:ℝ)*k ≤ (m:ℝ)*k := by exact_mod_cast Nat.mul_le_mul_right k (Nat.succ_le_iff.mpr hj)
    have hd := h (N+j*k+k) (by omega) (by
      push_cast
      rw [show ((N:ℝ) + j*k + k - N) = (j+1:ℝ)*k by ring, abs_of_nonneg (by positivity)]
      exact hj')
    simp only [f,Nat.cast_add_one,Nat.add_mul,one_mul,← Nat.add_assoc]
    rw [show (y-3*η)*V + (j+1:ℝ)*k = (y-3*η)*V + j*k+k by ring]
    refine low_step hv hL (mul_pos (sub_pos.mpr hy) hV) hd ?_
    linarith [mul_le_mul_of_nonneg_right hl hV.le]
  · let f := fun j : ℕ => high v L k (N-j*k) ((y+3*η)*V-j*k)
    have hf : f 0 = high v L k N ((y+3*η)*V) := by simp [f]
    rw [← hf]
    refine contract f hr (high_bound hv hL) fun j hj => ?_
    have h₁ := Nat.mul_le_mul_right k hj.le
    have hj' : (j:ℝ)*k ≤ (m:ℝ)*k := by exact_mod_cast h₁
    have hd := h (N-j*k) (by omega) (by
      rw [Nat.cast_sub (h₁.trans hk.le),Nat.cast_mul,sub_right_comm,sub_self,zero_sub,
        abs_neg,abs_of_nonneg (by positivity)]
      exact hj')
    have hh : (y+2*η)*V ≤ (y+3*η)*V - j*k := by linarith
    simp only [f,Nat.cast_add_one,Nat.add_mul,one_mul,← Nat.sub_sub]
    rw [show (y+3*η)*V - (j+1:ℝ)*k = (y+3*η)*V-j*k-k by ring]
    refine high_step hv hL (lt_of_lt_of_le (by positivity) hh) hd ?_
    linarith [mul_le_mul_of_nonneg_right hu hV.le, mul_le_mul_of_nonneg_right hh hr]

end Bulk.Empirical

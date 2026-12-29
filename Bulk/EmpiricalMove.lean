module

public import Bulk.EmpiricalCompare

/-! # Transport both tails by one real cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Empirical

open Finset Filter Topology Fugacity Tag
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L V D x y z a b c ε η r s : ℝ} {N n m j k i : ℕ}

def low (v : Space → ℝ≥0∞) (L : ℝ) (k N : ℕ) (s : ℝ) :=
  avg v L N k fun t => if t ≤ s then 1 else 0

def high (v : Space → ℝ≥0∞) (L : ℝ) (k N : ℕ) (s : ℝ) :=
  avg v L N k fun t => if s ≤ t then 1 else 0

lemma low_bound (hv : IsRepulsive v) (hL : 0 < L) : low v L k N s ≤ 1 :=
  le_trans (mono (f:=fun t => if t ≤ s then 1 else 0) hv hL
    (g:=fun _ => 1) (fun _ _ => by split <;> norm_num)) (const hv hL N k 1).le

lemma high_bound (hv : IsRepulsive v) (hL : 0 < L) : high v L k N s ≤ 1 :=
  le_trans (mono (f:=fun t => if s ≤ t then 1 else 0) hv hL
    (g:=fun _ => 1) (fun _ _ => by split <;> norm_num)) (const hv hL N k 1).le

lemma low_step (hv : IsRepulsive v) (hL : 0 < L) (ha : 0 < a)
    (h : compareAt v L (N+k) k a b) (hs : s+k ≤ a*r) :
    low v L k N s ≤ r * low v L k (N+k) (s+k) := by
  let f := fun t : ℝ => if t ≤ s+k then (1:ℝ) else 0
  have hf : ∀ t, 0 ≤ f t := fun t => by unfold f; split <;> norm_num
  have hh := (h f hf).1
  simp only [Nat.add_sub_cancel, f,show ∀ t : ℝ, (k:ℝ)+t ≤ s+k ↔ t ≤ s from
    fun t => by constructor <;> intro h <;> linarith] at hh
  rw [← mul_le_mul_iff_right₀ ha,← mul_assoc]
  refine hh.trans ?_
  unfold low
  rw [← scale]
  refine mono hv hL fun t _ => ?_
  split <;> simp only [mul_one,mul_zero] <;> linarith

lemma high_step (hv : IsRepulsive v) (hL : 0 < L) (hs : 0 < s)
    (h : compareAt v L N k a b) (hb : b ≤ s*r) :
    high v L k N s ≤ r * high v L k (N-k) (s-k) := by
  let f := fun t : ℝ => if s ≤ t then (1:ℝ) else 0
  have hf : ∀ t, 0 ≤ f t := fun t => by unfold f; split <;> norm_num
  have hh := (h f hf).2
  have hp := nn (n:=N-k) (k:=k) hv hL (f:=fun t => f (k+t)) (fun _ => hf _)
  have hu := hh.trans (mul_le_mul_of_nonneg_right hb hp)
  simp only [f,show ∀ t : ℝ, s ≤ (k:ℝ)+t ↔ s-k ≤ t from
    fun t => by constructor <;> intro h <;> linarith] at hu
  rw [← mul_le_mul_iff_right₀ hs,← mul_assoc]
  refine le_trans ?_ hu
  unfold high
  rw [← scale]
  refine mono hv hL fun t _ => ?_
  split <;> simp only [mul_one,mul_zero] <;> linarith

end Bulk.Empirical

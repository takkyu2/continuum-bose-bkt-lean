module

public import Bulk.BasinPrice

/-! # Exponential bounds for the two tails of a weighted partition sequence -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Basin
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet Current
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {f : Space → ℝ} {o p : Space} {L T s t h a b c d ε R x y z : ℝ}
    {n j k m i q N : ℕ} {U V K M : ℝ≥0∞} {Z Y : ℕ → ℝ≥0∞}

structure Slab (x a : ℝ) (N : ℕ) (Z : ℕ → ℝ≥0∞) : Prop where
  positive : 0 < a
  order : 8*a ≤ x
  mass : 0 < Z N
  fin : Z N ≠ ∞
  left : ∀ j < N, Z j ≤ fac (x-8*a)*Z (j+1)
  right : ∀ j, N ≤ j → j < 2*N → fac (16*a)*Z (j+1) ≤ Z j

def paid (x a : ℝ) (N : ℕ) (Y : ℕ → ℝ≥0∞) (n : ℕ) := fac (price x a N n)*Y n

lemma paid_zero (x a : ℝ) (N : ℕ) (Y : ℕ → ℝ≥0∞) : paid x a N Y N = Y N := by
  simp [paid,price]

variable (w : Slab x a N Z)

include w in
lemma Slab.left_tail (hj : j ≤ N) :
    fac (8*a*(N-(j:ℝ))) * paid x a N Z j ≤ Z N := by
  induction hj using Nat.decreasingInduction with
  | self => simp [paid_zero]
  | of_succ j hj ih =>
    unfold paid at *
    rw [before w.order hj.le,← mul_assoc,fac_mul]
    rw [before w.order hj,← mul_assoc,fac_mul] at ih
    refine le_trans (mul_le_mul_right (w.left j hj) _) (le_trans (le_of_eq ?_) ih)
    rw [← mul_assoc,fac_mul]
    push_cast;ring_nf

include w in
lemma Slab.right_tail (hj : N ≤ j) (hj' : j ≤ 2*N) :
    fac (8*a*(j-(N:ℝ))) * paid x a N Z j ≤ Z N := by
  induction j,hj using Nat.le_induction with
  | base => simp [paid_zero]
  | succ j hj ih =>
    have hh := le_trans (mul_le_mul_right (w.right j hj hj')
      (fac (8*a*(j-(N:ℝ))) * fac (price x a N j))) (le_trans (le_of_eq (mul_assoc _ _ _)) (ih (by omega)))
    refine le_trans (le_of_eq ?_) hh
    rw [paid,after w.order (Nat.le.step hj),after w.order hj,← mul_assoc,fac_mul,fac_mul,
      ← mul_assoc,fac_mul]
    push_cast;ring_nf

include w in
lemma Slab.middle (hj : j ≤ 2*N) : paid x a N Z j ≤ Z N := by
  have ha := w.positive
  rcases le_total j N with h|h
  · refine le_trans (le_mul_of_one_le_left' ?_) (w.left_tail h)
    rw [← fac_zero,fac_le]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h))
  refine le_trans (le_mul_of_one_le_left' ?_) (w.right_tail h hj)
  rw [← fac_zero,fac_le]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h))

end Bulk.Basin

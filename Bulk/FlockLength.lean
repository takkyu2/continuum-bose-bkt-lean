module

public import Bulk.FlockRank
public import Bulk.RouteDouble

/-! # The rank statistic on the original permutation, allowing fewer than r cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Wire Net Route Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m : ℕ} {V : Type*}
    {r : ℕ} [NeZero r] {π : Perm ι} {I : Fin r → ι}

def lengths (r : ℕ) [NeZero r] (π : Perm ι) :=
  insert (0:ℝ) (Finset.univ.image (score (r := r) π Finset.univ))

omit [DecidableEq ι] in
lemma zero_mem (r : ℕ) [NeZero r] (π : Perm ι) : 0 ∈ lengths r π := Finset.mem_insert_self _ _

def lengthAt (r : ℕ) [NeZero r] (π : Perm ι) :=
  (lengths r π).max' ⟨0,zero_mem r π⟩

lemma score_bound (π : Perm ι) (I : Fin r → ι) :
    score π Finset.univ I ≤ lengthAt r π :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

def crowded (r : ℕ) (π : Perm ι) (x : ℝ) :=
  ∃ I : Fin r → ι, apart π I ∧ ∀ i, x ≤ ((orbit π (I i)).card:ℝ)

variable (r : ℕ) [NeZero r]

lemma length_nn (π : Perm ι) : 0 ≤ lengthAt r π := Finset.le_max' _ _ (zero_mem r π)

lemma length_witness (π : Perm ι) (hp : 0 < lengthAt r π) :
    crowded r π (lengthAt r π) := by
  have hm : lengthAt r π ∈ lengths r π := Finset.max'_mem _ _
  obtain ⟨I,_,he⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hm).resolve_left hp.ne')
  have hh : apart π I := by
    by_contra hn
    rw [score,seats_alt,ite_eq_right hn] at he
    exact hp.ne he
  refine ⟨I,hh,fun i => ?_⟩
  have h := score_le π Finset.univ I i
  rw [seats_alt,ite_eq_left hh,count,count_univ,he] at h
  exact h

lemma length_le (π : Perm ι) : lengthAt r π ≤ Fintype.card ι := by
  rcases (length_nn r π).eq_or_lt with h|h
  · exact h.ge.trans (Nat.cast_nonneg _)
  obtain ⟨I,_,hi⟩ := length_witness r π h
  exact (hi 0).trans (Nat.cast_le.mpr (Finset.card_le_univ _))

lemma length_if (π : Perm ι) {x : ℝ} (hx : 0 ≤ x) :
    lengthAt r π ≤ x + Fintype.card ι * mark (crowded r π x) := by
  rcases le_or_gt (lengthAt r π) x with h|h
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (mark_nn _)))
  obtain ⟨I,hi,hh⟩ := length_witness r π (hx.trans_lt h)
  rw [mark_true (show crowded r π x from ⟨I,hi,fun i => h.le.trans (hh i)⟩),mul_one]
  exact (length_le r π).trans (le_add_of_nonneg_left hx)

end Bulk.Flock

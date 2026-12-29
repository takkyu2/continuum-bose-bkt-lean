module

public import Bulk.FlockPairs

/-! # Testing the least occupied of a family of distinct cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Block Wire Net Classical

variable {ι : Type*} {r : ℕ} [NeZero r] {π : Perm ι}
    {I H : Fin r → ι} {S T R : Finset ι}

def ballot (π : Perm ι) (I : Fin r → ι) (k : Fin r) (i : ι) :=
  if apart π I then hit π (I k) i else 0

def seats (π : Perm ι) (S : Finset ι) (I : Fin r → ι) (k : Fin r) :=
  ∑ i ∈ S, ballot π I k i

lemma least_exists (π : Perm ι) (S : Finset ι) (I : Fin r → ι) :
    ∃ k, ∀ j, seats π S I k ≤ seats π S I j := by
  obtain ⟨k,_,h⟩ := Finset.exists_min_image Finset.univ (seats π S I) Finset.univ_nonempty
  exact ⟨k,fun j => h _ (Finset.mem_univ j)⟩

def least (π : Perm ι) (S : Finset ι) (I : Fin r → ι) := (least_exists π S I).choose

def score (π : Perm ι) (S : Finset ι) (I : Fin r → ι) := seats π S I (least π S I)

lemma score_le (π : Perm ι) (S : Finset ι) (I : Fin r → ι) (k : Fin r) :
    score π S I ≤ seats π S I k := (least_exists π S I).choose_spec _

omit [NeZero r] in
lemma ballot_mem (π : Perm ι) (I : Fin r → ι) (k : Fin r) (i : ι) :
    0 ≤ ballot π I k i ∧ ballot π I k i ≤ 1 := by
  rw [ballot]
  split
  · exact hit_mem _ _ _
  exact ⟨le_rfl,zero_le_one⟩

lemma ballot_test (I : Perm ι → Fin r → ι) (k : Perm ι → Fin r) :
    CycleTest (fun π => ballot π (I π) (k π)) := by
  refine ⟨fun π i => by simp [ballot,hit_step],fun π i => ?_⟩
  rw [abs_of_nonneg (ballot_mem _ _ _ _).1]
  exact (ballot_mem _ _ _ _).2

lemma seats_nn (π : Perm ι) (S : Finset ι) (I : Fin r → ι) (k : Fin r) :
    0 ≤ seats π S I k := Finset.sum_nonneg fun _ _ => (ballot_mem _ _ _ _).1

lemma seats_le (π : Perm ι) (S : Finset ι) (I : Fin r → ι) (k : Fin r) :
    seats π S I k ≤ S.card :=
  (Finset.sum_le_sum fun _ _ => (ballot_mem _ _ _ _).2).trans (by simp)

omit [NeZero r] in
lemma seats_alt (π : Perm ι) (S : Finset ι) (I : Fin r → ι) (k : Fin r) :
    seats π S I k = if apart π I then count π S (I k) else 0 := by
  by_cases h : apart π I <;> simp [ballot,seats,count,h]

end Bulk.Flock

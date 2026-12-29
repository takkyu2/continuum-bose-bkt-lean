module

public import Bulk.FlockScore

/-! # The largest possible minimum occupancy of r distinct cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Block Wire Net Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {r : ℕ} [NeZero r] {π : Perm ι}
    {I H : Fin r → ι} {S T R : Finset ι}

lemma best_exists (r : ℕ) [NeZero r] (G : Network ι V b m) (π : Perm ι) (T : Finset ι) :
    ∃ I : Fin r → ι, ∀ H : Fin r → ι, score π T H ≤ score π T I := by
  obtain ⟨I,_,h⟩ := Finset.exists_max_image Finset.univ (score (r := r) π T)
    ⟨fun _ => zeroLabel G,Finset.mem_univ _⟩
  exact ⟨I,fun H => h H (Finset.mem_univ _)⟩

def best (r : ℕ) [NeZero r] (G : Network ι V b m) (π : Perm ι) (T : Finset ι) :=
  (best_exists r G π T).choose

def prize (r : ℕ) [NeZero r] (G : Network ι V b m) (π : Perm ι) (T : Finset ι) :=
  score π T (best r G π T)

def fraction (r : ℕ) [NeZero r] (G : Network ι V b m) (π : Perm ι) (T : Finset ι) :=
  prize r G π T / T.card

lemma prize_ge (G : Network ι V b m) (π : Perm ι) (T : Finset ι) (H : Fin r → ι) :
    score π T H ≤ prize r G π T := (best_exists r G π T).choose_spec H

variable (r : ℕ) [NeZero r]

lemma prize_nn (G : Network ι V b m) (π : Perm ι) (T : Finset ι) : 0 ≤ prize r G π T :=
  seats_nn _ _ _ _

lemma prize_le (G : Network ι V b m) (π : Perm ι) (T : Finset ι) : prize r G π T ≤ T.card :=
  seats_le _ _ _ _

lemma prize_diff (G : Network ι V b m) (π : Perm ι) (T R : Finset ι) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, count π T i ≤ count π R i + u) : prize r G π T ≤ prize r G π R + u := by
  let I := best r G π T
  let k := least π R I
  refine (score_le π T I k).trans (le_trans ?_ (add_le_add (prize_ge G π R I) le_rfl))
  change seats π T I k ≤ seats π R I k + u
  rw [seats_alt,seats_alt]
  split
  · exact h _
  linarith

lemma prize_mono (G : Network ι V b m) (π : Perm ι) (h : T ⊆ R) :
    prize r G π T ≤ prize r G π R := by
  simpa only [add_zero] using prize_diff r G π T R le_rfl
    (fun i => (count_mono π h i).trans (le_add_of_nonneg_right le_rfl))

lemma prize_gain (G : Network ι V b m) (π : Perm ι) (h : T ⊆ R) :
    prize r G π R ≤ prize r G π T + ((R.card:ℝ) - T.card) :=
  prize_diff r G π R T (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_card h))) (count_gain π h)

end Bulk.Flock

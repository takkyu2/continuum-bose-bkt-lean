module

public import Bulk.NetCompare
public import Bulk.WireJoin

/-! # Maximum occupancy of one cycle on a finite set of wires -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


def count (π : Perm ι) (T : Finset ι) (i : ι) := ∑ t ∈ T, hit π i t

variable {π : Perm ι}

omit [Fintype ι] [DecidableEq ι] in
lemma count_nn (π : Perm ι) (T : Finset ι) (i : ι) : 0 ≤ count π T i :=
  Finset.sum_nonneg fun _ _ => (hit_mem _ _ _).1

omit [Fintype ι] [DecidableEq ι] in
lemma count_le (π : Perm ι) (T : Finset ι) (i : ι) : count π T i ≤ T.card :=
  (Finset.sum_le_sum fun _ _ => (hit_mem _ _ _).2).trans (by simp)

omit [Fintype ι] [DecidableEq ι] in
lemma count_mono (π : Perm ι) (h : T ⊆ R) (i : ι) : count π T i ≤ count π R i :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => (hit_mem _ _ _).1

omit [Fintype ι] in
lemma count_gain (π : Perm ι) (h : T ⊆ R) (i : ι) :
    count π R i ≤ count π T i + ((R.card:ℝ) - T.card) := by
  have he : count π (R \ T) i + count π T i = count π R i :=
    Finset.sum_sdiff h
  have h1 := count_le π (R \ T) i
  rw [Finset.card_sdiff_of_subset h,Nat.cast_sub (Finset.card_le_card h)] at h1
  linarith

def zeroLabel (G : Network ι V b m) : ι := G.label 0 (0,⟨0,by have := G.pos;omega⟩)

lemma winner_exists (G : Network ι V b m) (π : Perm ι) (T : Finset ι) :
    ∃ i, ∀ t, count π T t ≤ count π T i := by
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (count π T)
    ⟨zeroLabel G,Finset.mem_univ _⟩
  exact ⟨i,fun t => h t (Finset.mem_univ _)⟩

def winner (G : Network ι V b m) (π : Perm ι) (T : Finset ι) :=
  (winner_exists G π T).choose

def peak (G : Network ι V b m) (π : Perm ι) (T : Finset ι) := count π T (winner G π T)
def share (G : Network ι V b m) (π : Perm ι) (T : Finset ι) := peak G π T / T.card

lemma peak_nn (G : Network ι V b m) (π : Perm ι) (T : Finset ι) : 0 ≤ peak G π T :=
  count_nn _ _ _

lemma peak_le (G : Network ι V b m) (π : Perm ι) (T : Finset ι) : peak G π T ≤ T.card :=
  count_le _ _ _

lemma peak_ge (G : Network ι V b m) (π : Perm ι) (T : Finset ι) (i : ι) :
    count π T i ≤ peak G π T := (winner_exists G π T).choose_spec i

lemma peak_mono (G : Network ι V b m) (π : Perm ι) (h : T ⊆ R) :
    peak G π T ≤ peak G π R := (count_mono π h _).trans (peak_ge _ _ _ _)

lemma peak_gain (G : Network ι V b m) (π : Perm ι) (h : T ⊆ R) :
    peak G π R ≤ peak G π T + ((R.card:ℝ) - T.card) :=
  (count_gain π h _).trans (add_le_add (peak_ge _ _ _ _) le_rfl)

lemma share_nn (G : Network ι V b m) (π : Perm ι) (T : Finset ι) : 0 ≤ share G π T :=
  div_nonneg (peak_nn _ _ _) (Nat.cast_nonneg _)

lemma share_le (G : Network ι V b m) (π : Perm ι) (T : Finset ι) : share G π T ≤ 1 :=
  div_le_one_of_le₀ (peak_le _ _ _) (Nat.cast_nonneg _)

lemma share_mul (G : Network ι V b m) (π : Perm ι) (T : Finset ι) :
    share G π T * T.card = peak G π T := by
  unfold share
  rcases (Nat.cast_nonneg T.card : (0:ℝ) ≤ _).eq_or_lt with e|e
  · linarith [peak_nn G π T,peak_le G π T,show peak G π T / (T.card:ℝ) * T.card = 0 by rw [← e];ring]
  exact div_mul_cancel₀ _ e.ne'

omit [Fintype ι] [DecidableEq ι] in
lemma hit_test (f : Perm ι → ι) : CycleTest (fun π => hit π (f π)) :=
  ⟨fun π => hit_step _ _,fun π i => by
    rw [abs_of_nonneg (hit_mem _ _ _).1];exact (hit_mem _ _ _).2⟩

end Bulk.Net

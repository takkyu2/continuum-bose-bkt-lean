module

public import Bulk.RushChange
public import Bulk.CaneVisit

/-! # Packing loss with a cutoff for an overfull ball -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rush
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Filter Topology Lagoon Current Pond Cane
open scoped ENNReal Nat
open Classical
variable {L T t s a b h c d ε R A K : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {i : Fin n} {O : Fin m → Space}
    {S : Finset (Fin n)}

def num (L R : ℝ) (o : Space) (P : Vec Space n) : ℝ :=
  ∑ i, if Inside L (2*R) o (P i) then 1 else 0

def trim (K x y : ℝ) := min (x-y) (max 0 (K-x))

def loss (L R b K : ℝ) (o : Space) (P : Vec Space n) :=
  trim K (num L R o P) (rank L R b o P)

def damage (L R b K : ℝ) (O : Fin m → Space) : Reed.Score :=
  fun _ P => ∑ j, loss L R b K (O j) P

lemma num_meas (L R : ℝ) (o : Space) (n : ℕ) : Measurable (num L R o (n:=n)) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (measurableSet_lt ((Choice.measurable_torusNorm L).comp
    (f:=fun P : Vec Space n => P i - o) (by fun_prop)) measurable_const) measurable_const measurable_const

lemma count_eq (L R : ℝ) (o : Space) (P : Vec Space n) :
    Cane.count L R o P = ENNReal.ofReal (num L R o P) := by
  rw [num,ENNReal.ofReal_sum_of_nonneg (by intro i _;split <;> simp)]
  refine sum_congr rfl fun i _ => ?_
  unfold disk;split <;> simp

lemma num_card (L R : ℝ) (o : Space) (P : Vec Space n) :
    num L R o P = (starts L (2*R) o P).card := by
  simp [num,starts,← sum_filter]

lemma num_put (L R : ℝ) (o p : Space) (P : Vec Space n) :
    num L R o (put p P) = (if Inside L (2*R) o p then 1 else 0) + num L R o P := by
  simp only [num,Fin.sum_univ_succ,put_zero,put_succ]

lemma num_perm (L R : ℝ) (o : Space) (P : Vec Space n) (σ : Perm (Fin n)) :
    num L R o (P ∘ σ) = num L R o P :=
  Equiv.sum_comp σ (fun i => if Inside L (2*R) o (P i) then (1:ℝ) else 0)

lemma rank_num (L R b : ℝ) (o : Space) (P : Vec Space n) : rank L R b o P ≤ num L R o P := by
  rw [num_card]
  refine rank_le (by positivity) fun S hs => Nat.cast_le.mpr (card_le_card ?_)
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,(hs i hi).1⟩

lemma loss_nn (L R b K : ℝ) (o : Space) (P : Vec Space n) : 0 ≤ loss L R b K o P :=
  le_min (sub_nonneg.mpr (rank_num _ _ _ _ _)) (le_max_left _ _)

lemma loss_le (L R b K : ℝ) (o : Space) (P : Vec Space n) : loss L R b K o P ≤ num L R o P :=
  (min_le_left _ _).trans (sub_le_self _ (rank_nn _ _ _ _ _))

lemma loss_put (L R b K : ℝ) (o p : Space) (P : Vec Space n) :
    |loss L R b K o (put p P) - loss L R b K o P| ≤ if Inside L (2*R) o p then 1 else 0 := by
  obtain ⟨hl,hu⟩ := rank_put L R b o p P
  unfold loss trim
  rw [num_put]
  split_ifs at * <;> simp only [abs_le] <;> grind

end Bulk.Rush

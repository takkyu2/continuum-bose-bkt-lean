module

public import Bulk.CaneSites
public import Bulk.SurviveArms

/-! # Largest set of separated labels in a ball -/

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

def Clear (L R b : ℝ) (o : Space) (P : Vec Space n) (S : Finset (Fin n)) :=
  ∀ i ∈ S, Inside L (2*R) o (P i) ∧ ∀ j ∈ S, i ≠ j → b ≤ torusNorm L (P j-P i)

def value (L R b : ℝ) (o : Space) (P : Vec Space n) (S : Finset (Fin n)) : ℝ :=
  if Clear L R b o P S then S.card else 0

def rank (L R b : ℝ) (o : Space) (P : Vec Space n) :=
  univ.sup' univ_nonempty (value L R b o P)

lemma clear_meas (L R b : ℝ) (o : Space) (S : Finset (Fin n)) :
    MeasurableSet {P : Vec Space n | Clear L R b o P S} := by
  unfold Clear Inside
  refine Survive.measurableSet_forall_mem S fun i => ?_
  rw [Set.setOf_and]
  apply MeasurableSet.inter
  · exact measurableSet_lt ((Choice.measurable_torusNorm L).comp
      (f:=fun P : Vec Space n => P i - o) (by fun_prop)) measurable_const
  refine Survive.measurableSet_forall_mem S fun j => ?_
  by_cases h : i = j
  · simp [h]
  simp only [h,true_implies,ne_eq,not_false_eq_true]
  exact measurableSet_le measurable_const ((Choice.measurable_torusNorm L).comp
    (f:=fun P : Vec Space n => P j - P i) (by fun_prop))

lemma rank_meas (L R b : ℝ) (o : Space) (n : ℕ) :
    Measurable (rank L R b o (n:=n)) := by
  have he : rank L R b o (n:=n) = univ.sup' univ_nonempty
      (fun S : Finset (Fin n) => fun P : Vec Space n => value L R b o P S) := by
    funext P; simp only [rank,Finset.sup'_apply]
  rw [he]
  refine Finset.measurable_sup' _ fun S _ => ?_
  exact Measurable.ite (clear_meas L R b o S) measurable_const measurable_const

lemma rank_ge (h : Clear L R b o P S) : (S.card:ℝ) ≤ rank L R b o P := by
  have he := Finset.le_sup' (value L R b o P) (mem_univ S)
  rw [value,if_pos h] at he
  exact he

lemma rank_nn (L R b : ℝ) (o : Space) (P : Vec Space n) : 0 ≤ rank L R b o P := by
  simpa using rank_ge (P:=P) (L:=L) (R:=R) (b:=b) (o:=o) (S:=∅) (by simp [Clear])

lemma rank_le (ha : 0 ≤ a) (h : ∀ S, Clear L R b o P S → (S.card:ℝ) ≤ a) :
    rank L R b o P ≤ a := by
  refine Finset.sup'_le _ _ fun S _ => ?_
  unfold value
  split
  · exact h S ‹_›
  exact ha

lemma attain (L R b : ℝ) (o : Space) (P : Vec Space n) :
    ∃ S, Clear L R b o P S ∧ (S.card:ℝ) = rank L R b o P := by
  obtain ⟨S,_,h⟩ := Finset.exists_max_image univ (value L R b o P) univ_nonempty
  have hm : rank L R b o P = value L R b o P S :=
    le_antisymm (Finset.sup'_le _ _ h) (Finset.le_sup' _ (mem_univ S))
  rw [hm,value]
  split
  · exact ⟨S,‹_›,rfl⟩
  exact ⟨∅,by simp [Clear],by simp⟩

end Bulk.Rush

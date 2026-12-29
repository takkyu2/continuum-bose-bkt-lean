module

public import Bulk.RushLoss

/-! # Every close neighbour gives a witness after the root is removed -/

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

lemma restore (P : Vec Space (n+1)) (i : Fin (n+1)) :
    put (P i) (Bay.rest i P) = P ∘ swap 0 i := by
  funext k
  cases k using Fin.cases
  · simp
  · rfl

lemma rest_num (L R : ℝ) (o : Space) (P : Vec Space (n+1)) (i : Fin (n+1)) :
    num L R o (Bay.rest i P) ≤ num L R o P := by
  have hh := num_perm L R o P (swap 0 i)
  rw [← restore,num_put] at hh
  split at hh <;> linarith

lemma remain (P : Vec Space (n+1)) {i j : Fin (n+1)} (h : i ≠ j) :
    ∃ l : Fin n, Bay.rest i P l = P j := by
  have hh : swap 0 i j ≠ 0 := by
    intro he
    have ha := congrArg (swap 0 i) he
    simp at ha; exact h ha.symm
  obtain ⟨l,hl⟩ := Fin.exists_succ_eq_of_ne_zero hh
  refine ⟨l,?_⟩
  change P (swap 0 i l.succ) = _
  simp [hl]

def mark (L R b K : ℝ) (o : Space) (P : Vec Space (n+1)) (i : Fin (n+1)) :=
  flag L R b (ENNReal.ofReal K) o (P i) (Bay.rest i P)

lemma detects {P : Vec Space (n+1)} {i l : Fin (n+1)}
    (hc : num L R o P ≤ K) (hd : i ≠ l) (hl : Inside L (2*R) o (P l))
    (hb : torusNorm L (P l-P i) < b) :
    1 ≤ mark L R b K o P i := by
  have hk := ENNReal.ofReal_le_ofReal ((rest_num L R o P i).trans hc)
  rw [mark,flag,count_eq,if_pos hk]
  refine le_min le_rfl ?_
  obtain ⟨j,hj⟩ := remain P hd
  unfold meetings
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ j))
  rw [hj,disk,disk,if_pos hl,if_pos (show Inside L b (P i) (P l) from hb),one_mul]

def alone (L R b K : ℝ) (o : Space) (P : Vec Space (n+1)) :=
  (starts L (2*R) o P).filter (fun i => mark L R b K o P i < 1)

lemma clear_alone {P : Vec Space (n+1)} (hc : num L R o P ≤ K) (b : ℝ) :
    Clear L R b o P (alone L R b K o P) := by
  intro i hi
  have h₁ := mem_filter.mp hi
  refine ⟨(mem_filter.mp h₁.1).2,?_⟩
  intro l hl he
  have h₂ := (mem_filter.mp (mem_filter.mp hl).1).2
  exact le_of_not_gt fun h => (not_le.mpr h₁.2) (detects hc he h₂ h)

end Bulk.Rush

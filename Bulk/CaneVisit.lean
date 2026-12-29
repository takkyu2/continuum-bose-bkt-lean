module

public import Bulk.CaneSites

/-! # A witness among the remaining points of a ball -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cane
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology Lagoon Current Pond Inlet
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {i : Fin n} {O : Fin m → Space} {U V B K H : ℝ≥0∞}

def count (L R : ℝ) (o : Space) (P : Vec Space n) := ∑ i, disk L (2*R) o (P i)

def meetings (L R b : ℝ) (o q : Space) (P : Vec Space n) :=
  ∑ i, disk L (2*R) o (P i) * disk L b q (P i)

def flag (L R b : ℝ) (K : ℝ≥0∞) (o q : Space) (P : Vec Space n) :=
  if count L R o P ≤ K then min 1 (meetings L R b o q P) else 0

def witness (L R b : ℝ) (K : ℝ≥0∞) (O : Fin m → Space) (q : Space) : Weight :=
  fun _ P => ∑ j, disk L (2*R) (O j) q * flag L R b K (O j) q P

lemma flag_meas (L R b : ℝ) (K : ℝ≥0∞) (o : Space) (n : ℕ) :
    Measurable (fun z : Space × Vec Space n => flag L R b K o z.1 z.2) := by
  unfold flag count meetings
  apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) _ measurable_const
  fun_prop

lemma witness_meas (L R b : ℝ) (K : ℝ≥0∞) (O : Fin m → Space) (n : ℕ) :
    Measurable (fun z : Space × Vec Space n => witness L R b K O z.1 n z.2) :=
  Finset.measurable_sum _ fun i _ => Measurable.mul (by fun_prop) (flag_meas _ _ _ _ _ _)

lemma flag_le (L R b : ℝ) (K : ℝ≥0∞) (o q : Space) (P : Vec Space n) : flag L R b K o q P ≤ 1 := by
  unfold flag; split
  · exact min_le_left _ _
  exact bot_le

lemma witness_le (h : Separated L R O) (hR : 0 < R) (b : ℝ) (K : ℝ≥0∞) (q : Space)
    (P : Vec Space n) : witness L R b K O q n P ≤ 1 :=
  (sum_le_sum fun j _ => mul_le_of_le_one_right' (flag_le _ _ _ _ _ _ _)).trans
    (roots_le h hR q)

lemma flag_perm (L R b : ℝ) (K : ℝ≥0∞) (o q : Space) (P : Vec Space n) (σ : Perm (Fin n)) :
    flag L R b K o q (P ∘ σ) = flag L R b K o q P := by
  have he : count L R o (P ∘ σ) = count L R o P :=
    Equiv.sum_comp σ (fun i => disk L (2*R) o (P i))
  have he' : meetings L R b o q (P ∘ σ) = meetings L R b o q P :=
    Equiv.sum_comp σ (fun i => disk L (2*R) o (P i) * disk L b q (P i))
  rw [flag,flag,he,he']

lemma count_put (L R : ℝ) (o p : Space) (P : Vec Space n) :
    count L R o (put p P) = disk L (2*R) o p + count L R o P := by
  simp [count,Fin.sum_univ_succ]

lemma flag_step (L R b : ℝ) (K : ℝ≥0∞) (o q : Space) (P : Vec Space n) (p : Space) :
    flag L R b K o q (put p P) ≤ flag L R b K o q P + disk L b q p * disk L (2*R) o p := by
  by_cases he : count L R o (put p P) ≤ K
  · have he' : count L R o P ≤ K := by rw [count_put] at he;exact le_trans (le_add_left le_rfl) he
    simp only [flag,if_pos he,if_pos he',meetings,Fin.sum_univ_succ,put_zero,put_succ]
    rw [← min_add_add_right]
    exact min_le_min le_self_add (le_of_eq (by rw [mul_comm,add_comm]))
  simp [flag,he]

end Bulk.Cane

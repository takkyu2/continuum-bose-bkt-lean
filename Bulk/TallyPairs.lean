module

public import Bulk.RouteEstimate

/-! # Counting ordered pairs on the physical permutation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tally
open Block Wire Route Classical Sum
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ} {π α β : Perm ι}
    {W T : Finset ι} {X : ι → Point} {c : ι → Paint}


def pairs (W : Finset ι) (π : Perm ι) := ∑ i ∈ W, ∑ l ∈ W, hit π i l
def score (W : Finset ι) (π : Perm ι) := min (Real.sqrt (pairs W π)) (longest π)
def painted (c : ι → Paint) := Finset.univ.filter fun i => c i ≠ none

omit [DecidableEq ι] in
lemma pairs_nn (W : Finset ι) (π : Perm ι) : 0 ≤ pairs W π :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hit_mem ..).1

omit [DecidableEq ι] in
lemma score_nn (W : Finset ι) (π : Perm ι) : 0 ≤ score W π := le_min (Real.sqrt_nonneg _) (long_nn _)

omit [DecidableEq ι] in
lemma score_mono (h : T ⊆ W) (π : Perm ι) : score T π ≤ score W π := by
  refine min_le_min (Real.sqrt_le_sqrt ?_) le_rfl
  exact (Finset.sum_le_sum (s:=T) fun i _ => Net.count_mono π h i).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => Net.count_nn π W i)

omit [DecidableEq ι] in
lemma hit_mul (π : Perm ι) (i k l : ι) : hit π i k * hit π i l ≤ hit π k l := by
  by_cases hk : π.SameCycle i k
  · by_cases hl : π.SameCycle i l
    · simp [hit,hk,hl,hk.symm.trans hl]
    rw [show hit π i l = 0 from mark_false hl,mul_zero]
    exact (hit_mem ..).1
  rw [show hit π i k = 0 from mark_false hk,zero_mul]
  exact (hit_mem ..).1

omit [DecidableEq ι] in
lemma count_le_score (π : Perm ι) (W : Finset ι) (i : ι) : Net.count π W i ≤ score W π := by
  refine le_min (Real.le_sqrt_of_sq_le ?_) ?_
  · simp only [Net.count,sq,Finset.sum_mul,Finset.mul_sum,pairs]
    exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => (mul_comm ..).le.trans (hit_mul π i k l)
  refine (Net.count_mono π (Finset.subset_univ W) i).trans ?_
  rw [Net.count,count_univ]
  exact long_ge π i


end Bulk.Tally

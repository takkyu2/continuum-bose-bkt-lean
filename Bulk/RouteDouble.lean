module

public import Bulk.NetParameters
public import BoseGas2D.Model

/-! # A doubled permutation records the two independently interchangeable ends -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


def doubled (π α β : Perm ι) : Perm (ι ⊕ ι) :=
  (sumComm ι ι).trans (sumCongr α (β * π))

def project (α : Perm ι) : ι ⊕ ι → ι := Sum.elim α.symm id

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma doubled_left (π α β : Perm ι) (i : ι) :
    doubled π α β (inl i) = inr (β (π i)) := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma doubled_right (π α β : Perm ι) (i : ι) :
    doubled π α β (inr i) = inl (α i) := rfl

omit [DecidableEq ι] in
lemma collapse {π α β : Perm ι} {i k : ι ⊕ ι} (h : (doubled π α β).SameCycle i k) :
    (β * π * α).SameCycle (project α i) (project α k) := by
  refine propagate h (p := fun t => (β * π * α).SameCycle (project α i) (project α t))
    .rfl ?_
  rintro (t|t) ht
  · have he : project α (doubled π α β (inl t)) = (β * π * α) (project α (inl t)) := by
      simp [project]
    rwa [he,Perm.sameCycle_apply_right]
  · simpa [project] using ht

def longest (π : Perm ι) : ℝ := (Finset.univ.sup (fun i => (orbit π i).card) : ℕ)

omit [DecidableEq ι] in
lemma long_ge (π : Perm ι) (i : ι) : ((orbit π i).card:ℝ) ≤ longest π :=
  Nat.cast_le.mpr (Finset.le_sup (f := fun i => (orbit π i).card) (Finset.mem_univ i))

omit [DecidableEq ι] in
lemma long_le (π : Perm ι) : longest π ≤ Fintype.card ι :=
  Nat.cast_le.mpr (Finset.sup_le fun _ _ => Finset.card_le_univ _)

omit [DecidableEq ι] in
lemma long_nn (π : Perm ι) : 0 ≤ longest π := Nat.cast_nonneg _

omit [DecidableEq ι] in
lemma count_univ (π : Perm ι) (i : ι) :
    (∑ k, hit π i k) = ((orbit π i).card:ℝ) := by
  have h := Finset.sum_filter (s := Finset.univ) (π.SameCycle i) (fun _ => (1:ℝ))
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at h
  unfold orbit
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases he : π.SameCycle i k <;> simp [hit,he]

omit [DecidableEq ι] in
lemma doubled_count (π α β : Perm ι) (i : ι ⊕ ι) :
    Net.count (doubled π α β) Finset.univ i ≤ 2 * longest (β * π * α) := by
  let f := hit (β * π * α) (project α i)
  have h (k) : hit (doubled π α β) i k ≤ f (project α k) := by
    by_cases he : (doubled π α β).SameCycle i k
    · unfold hit f
      simp [hit,he,collapse he]
    · rw [hit,mark_false he];exact mark_nn _
  refine (Finset.sum_le_sum fun k _ => h k).trans ?_
  rw [Fintype.sum_sum_type]
  change (∑ k, f (α.symm k)) + (∑ k, f k) ≤ _
  rw [Equiv.sum_comp,← two_mul]
  unfold f
  rw [count_univ]
  exact mul_le_mul_of_nonneg_left (long_ge _ _) (by norm_num)

end Bulk.Route

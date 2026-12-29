module

public import Bulk.WatchBit

/-! # The cost of a high mark count and of many local collisions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Watch
open Finset Wire Sail Classical
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Type} {n m k r : ℕ}
    {π : Perm ι} {i j l : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}


lemma crowd (hw : UnitLaw (markWeight α (ι:=ι))) (S : Finset ι) (x : ℝ) :
    chance (markWeight α) (fun U => x ≤ ((S ∩ U).card:ℝ)) ≤
      Real.exp (Real.exp 1 * (S.card*α) - x) := by
  let P := fun i : ι => fun U : Finset ι => i ∈ U
  have he (U : Finset ι) : selected S P U = S ∩ U := by ext i;simp [selected,P]
  have h : ∀ i ∈ S, Reads {i} (expMark (P i)) :=
    fun i _ => exp_reads fun U V hh => hh i (mem_singleton_self _)
  have ht := tail (E:=fun i => {i}) hw h (fun _ _ _ _ h => by simp [h]) x
  simp only [he,P,bit hw,sum_const,nsmul_eq_mul] at ht
  exact ht

lemma collisions (hw : UnitLaw (markWeight α (ι:=ι))) {D : ι → Finset ι}
    (hi : ∀ i ∈ S, i ∈ D i) (hd : ∀ i ∈ S, ∀ l ∈ S, i ≠ l → Disjoint (D i) (D l)) (x : ℝ) :
    chance (markWeight α) (fun U => x ≤ ((selected S (collision D) U).card:ℝ)) ≤
      Real.exp (Real.exp 1 * (((S.biUnion D).card:ℝ)*α^2)-x) := by
  have hr (i) (h : i ∈ S) : Reads (D i) (expMark (collision D i)) := by
    refine exp_reads (fun U V he => ?_)
    unfold collision
    rw [he i (hi i h)]
    exact and_congr_right fun _ => exists_congr fun w => and_congr_right fun hw =>
      and_congr_right fun _ => he w hw
  refine (tail hw hr hd x).trans (Real.exp_le_exp.mpr (sub_le_sub ?_ le_rfl))
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
  rw [card_biUnion (by intro i hi l hl h;exact hd i hi l hl h),Nat.cast_sum,Finset.sum_mul]
  exact sum_le_sum fun i _ => collision_le hw D i

end Bulk.Watch

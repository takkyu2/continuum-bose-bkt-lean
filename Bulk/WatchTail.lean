module

public import Bulk.WatchCount

/-! # Exponential upper tails under disjoint local tests -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Watch
open Finset Wire Sail Classical
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Type} {n m k r : ℕ}
    {π : Perm ι} {i j l : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}


variable {A : Finset σ} {F : σ → Finset ι → ℝ} {P : σ → Finset ι → Prop} {E : σ → Finset ι}

lemma factor (h : UnitLaw (markWeight α (ι:=ι)))
    (hr : ∀ i ∈ A, Reads (E i) (F i))
    (hd : ∀ i ∈ A, ∀ l ∈ A, i ≠ l → Disjoint (E i) (E l)) :
    avg (markWeight α) (fun U => ∏ i ∈ A, F i U) = ∏ i ∈ A, avg (markWeight α) (F i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [prod_empty,h.const]
  | @insert i A hi ih =>
    have hm : ∀ l ∈ A, l ∈ insert i A := fun _ => mem_insert_of_mem
    have hh : ∀ l ∈ A, Reads (E l) (F l) := fun l hl => hr l (hm l hl)
    have he : Disjoint (E i) (A.biUnion E) := by
      rw [Finset.disjoint_left]
      intro j hj h'
      obtain ⟨l,hl,hl'⟩ := mem_biUnion.mp h'
      exact disjoint_left.mp (hd i (mem_insert_self ..) l (hm l hl) (by rintro rfl;contradiction)) hj hl'
    simp_rw [prod_insert hi]
    rw [Sail.independent h (hr i (mem_insert_self ..)) (product_reads hh) he,
      ih hh (fun i hi l hl => hd i (hm i hi) l (hm l hl))]

lemma tail (h : UnitLaw (markWeight α (ι:=ι)))
    (hr : ∀ i ∈ A, Reads (E i) (expMark (P i)))
    (hd : ∀ i ∈ A, ∀ l ∈ A, i ≠ l → Disjoint (E i) (E l)) (x : ℝ) :
    chance (markWeight α) (fun W => x ≤ (selected A P W).card) ≤
      Real.exp (Real.exp 1 * (∑ i ∈ A, chance (markWeight α) (P i)) - x) := by
  have hm (W : Finset ι) :
      mark (x ≤ (selected A P W).card) ≤ Real.exp (-x) * ∏ i ∈ A, expMark (P i) W := by
    have he : (∏ i ∈ A, expMark (P i) W) = Real.exp ((selected A P W).card:ℝ) := by
      simp only [expMark,mark,← Real.exp_sum,← sum_filter,selected,sum_const,nsmul_eq_mul,mul_one]
    rw [he,← Real.exp_add]
    by_cases hx : x ≤ (selected A P W).card
    · rw [mark_true hx,Real.one_le_exp_iff]; linarith
    rw [mark_false hx];exact (Real.exp_pos _).le
  refine (h.mono hm).trans ?_
  rw [avg_left,factor h hr hd,sub_eq_add_neg,add_comm _ (-x),Real.exp_add,Finset.mul_sum,Real.exp_sum]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ => h.nonneg fun _ => (Real.exp_pos _).le) (fun _ _ => exp_avg h _)) (Real.exp_pos _).le

end Bulk.Watch

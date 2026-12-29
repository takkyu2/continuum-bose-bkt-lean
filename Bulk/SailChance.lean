module

public import Bulk.SailTest
public import Bulk.SailInterval

/-! # Exact chance of selecting a start on a longer cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sail
open Finset Wire Classical
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t : ℕ}
    {π τ σ : Perm ι} {i l j : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}

lemma outside_trail (h : k < (orbit π i).card) : i ∉ trail π k i := by
  intro hi
  obtain ⟨r,hr,hk,he⟩ := on_trail.mp hi
  exact not_lt.mpr ((short_of_return hr he).trans hk) h

lemma single (h : k < (orbit π i).card) (α : ℝ) :
    chance (markWeight α) (fun U => Start π k U i) = α * (1-α)^(trail π k i).card := by
  have he (U : Finset ι) :
      mark (Start π k U i) = mark (∀ l ∈ trail π k i, l ∉ U) - mark (∀ l ∈ arc π k i, l ∉ U) := by
    rw [test,mark_and,arc,Finset.forall_mem_insert,mark_and,mark_not]
    ring
  unfold chance
  simp only [he,avg_sub]
  change chance (markWeight α) (fun U => ∀ l ∈ trail π k i, l ∉ U) -
      chance (markWeight α) (fun U => ∀ l ∈ arc π k i, l ∉ U) = _
  rw [no_bit,no_bit]
  rw [arc,card_insert_of_notMem (outside_trail h),pow_succ]
  ring

lemma success (h : k < (orbit π i).card) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hk : k*α ≤ 1/2) :
    α/2 ≤ chance (markWeight α) (fun U => Start π k U i) := by
  have hc : (trail π k i).card ≤ k := card_image_le.trans (card_range _).le
  have hc' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc) ha
  have h₁ := one_add_mul_le_pow (a:=-α) (by linarith) (trail π k i).card
  rw [single h]
  refine le_trans (by linarith : α/2 ≤ α*(1/2)) (mul_le_mul_of_nonneg_left ?_ ha)
  rw [sub_eq_add_neg]
  linarith

end Bulk.Sail

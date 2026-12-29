module

public import Bulk.ShiftPool

/-! # A lower bound for exact binary increments survives sparse opportunities -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open Finset Classical
variable {X E : Type} [Fintype X] [Nonempty X] [AddCommMonoid E]
  {a b c : ℝ} {r : E} {g : X → E} {f : E → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I] {G : I → X → E}
  {S U : Finset I}

def factor (n u : ℕ) : ℝ := 1 - 2^u * (127/128:ℝ)^n

lemma factor_adv (n u : ℕ) : factor n (u+1) ≤ factor n u := by
  unfold factor
  rw [pow_succ]
  linarith only [show 0 ≤ (2:ℝ)^u * (127/128:ℝ)^n by positivity]

lemma factor_step (n u : ℕ) :
    factor (n+1) (u+1) = factor n (u+1) + (factor n u - factor n (u+1))/64 := by
  unfold factor
  rw [pow_succ,pow_succ]
  ring

lemma pool_united (hs : Disjoint S U)
    (hu : ∀ x, c ≤ pool G U f x) (x : E) : c ≤ pool G (S ∪ U) f x := by
  induction S using Finset.induction_on generalizing x with
  | empty => simpa using hu x
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at hs
    have hsi : i ∉ S ∪ U := fun hi' => (mem_union.mp hi').elim hi hs.1
    rw [insert_union,pool_insert G hsi]
    exact le_avg _ (fun _ => ih hs.2 _)

lemma pool_bound (hc : 0 ≤ c) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ i ∈ S, Pairs (G i) r) (hs : Disjoint S U)
    (u : ℕ) (hu : ∀ x, c ≤ (flipAvg r)^[u] (pool G U f) x) (x : E) :
    factor S.card u * c ≤ pool G (S ∪ U) f x := by
  induction S using Finset.induction_on generalizing u x f with
  | empty =>
    simp only [empty_union,card_empty,factor,pow_zero,mul_one]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (one_le_pow₀ (by norm_num))) hc) (pool_ge G U hf x)
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at hs
    have hsi : i ∉ S ∪ U := fun hi' => (mem_union.mp hi').elim hi hs.1
    rw [insert_union,pool_insert G hsi,card_insert_of_notMem hi]
    have h' : ∀ j ∈ S, Pairs (G j) r := fun j hj => h j (mem_insert_of_mem hj)
    cases u with
    | zero =>
      have hle : factor (S.card+1) 0 ≤ 1 := sub_le_self _ (by positivity)
      have h₁ : ∀ y, c ≤ pool G (S ∪ U) f y := fun y => pool_united hs.2 hu y
      exact (mul_le_of_le_one_left hc hle).trans (le_avg _ (fun _ => h₁ _))
    | succ u =>
      rw [factor_step,add_mul,div_mul_eq_mul_div,sub_mul]
      refine (h i (mem_insert_self _ _)).share _ (mul_le_mul_of_nonneg_right
        (factor_adv _ _) hc) (fun _ => ih hf h' hs.2 _ hu _) ?_
      intro a b he
      rw [he,← add_assoc]
      change _ ≤ flipAvg r (pool G (S ∪ U) f) _
      rw [pool_flip]
      have hflip : ∀ x, c ≤ (flipAvg r)^[u] (pool G U (flipAvg r f)) x := by
        rw [← pool_flip]
        simpa only [Function.iterate_succ_apply] using hu
      exact ih (flip_nn hf _) h' hs.2 u hflip _

end Bulk.RelayShift

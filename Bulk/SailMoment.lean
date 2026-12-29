module

public import Bulk.SailChance
public import Bulk.SailFewer

/-! # Negative exponential moment of the selected count without coloring cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sail
open Finset Wire Classical
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t : ℕ}
    {π τ σ : Perm ι} {i l j : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}

lemma decompose (h : i ∉ S) (π : Perm ι) (k : ℕ) (U : Finset ι) :
    decay π k (insert i S) U = decay π k S U -
      (1-Real.exp (-1)) * (mark (Start π k U i) * decay π k S U) := by
  unfold decay hits
  by_cases hi : Start π k U i
  · have hm : insert i S ∩ starts π k U = insert i (S ∩ starts π k U) := by
      ext j
      by_cases he : j = i <;> simp [he,hi]
    rw [hm,card_insert_of_notMem (by simp [h]),Nat.cast_add,Nat.cast_one,neg_add,Real.exp_add,
      mark_true hi]
    ring
  have hm : insert i S ∩ starts π k U = S ∩ starts π k U := by
    ext j
    by_cases he : j = i <;> simp [he,hi]
  simp [hm,hi]

lemma decay_step (h : i ∉ S) (hi : k < (orbit π i).card)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hk : k*α ≤ 1/2) :
    avg (markWeight α) (decay π k (insert i S)) ≤
      Real.exp (-(α/4)) * avg (markWeight α) (decay π k S) := by
  have hw := law (ι:=ι) ha ha'
  have hn : 0 ≤ avg (markWeight α) (decay π k S) :=
    hw.nonneg (fun _ => (Real.exp_pos _).le)
  have hv : 1/2 ≤ 1-Real.exp (-1) := by
    rw [Real.exp_neg]
    have h₁ := Real.add_one_le_exp 1
    have h₂ : (Real.exp 1)⁻¹ ≤ 1/2 := by
      rw [← one_div];exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hp := (mul_le_mul_of_nonneg_right (success hi ha ha' hk) hn).trans (tilt_avg hw h π k)
  rw [funext (decompose h π k),avg_sub,avg_left]
  have ht := mul_le_mul hv hp (by positivity) (by linarith)
  linarith only [ht,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(α/4))) hn]

lemma moment (h : ∀ i ∈ S, k < (orbit π i).card)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hk : k*α ≤ 1/2) :
    avg (markWeight α) (decay π k S) ≤ Real.exp (-(S.card*α/4)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show decay π k ∅ = fun _ => 1 by funext U;simp [decay,hits], (law ha ha').const]
    simp
  | @insert i S hi ih =>
    have hh := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine le_trans (decay_step hi (h i (mem_insert_self _ _)) ha ha' hk)
      ((mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add,card_insert_of_notMem hi]
    push_cast
    congr 1
    ring

end Bulk.Sail

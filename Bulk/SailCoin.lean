module

public import Bulk.SailSpan

/-! # Resampling a prescribed set of independent bits -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sail
open Finset Wire Classical
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t : ℕ}
    {π τ σ : Perm ι} {i l j : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}

def splice (D U V : Finset ι) := (D ∩ U) ∪ (V \ D)

lemma mem_splice : i ∈ splice D U V ↔ i ∈ D ∧ i ∈ U ∨ i ∈ V ∧ i ∉ D := by simp [splice]

lemma splice_in (hi : i ∈ D) : i ∈ splice D U V ↔ i ∈ U := by simp [mem_splice,hi]

lemma splice_out (hi : i ∉ D) : i ∈ splice D U V ↔ i ∈ V := by simp [mem_splice,hi]

def mix (D : Finset ι) (w : Finset ι × Finset ι) :=
  (splice D w.1 w.2, splice D w.2 w.1)

lemma invol (D : Finset ι) : Function.Involutive (mix D) := by
  rintro ⟨U,V⟩
  refine Prod.ext ?_ ?_ <;> ext i <;> by_cases hi : i ∈ D <;> simp [mix,mem_splice,hi]

lemma card_splice (D U V : Finset ι) :
    (splice D U V).card = (D ∩ U).card + (V \ D).card := by
  apply card_union_of_disjoint
  exact Finset.disjoint_left.mpr (fun _ hu hv => (mem_sdiff.mp hv).2 (mem_inter.mp hu).1)

lemma splice_weight (D U V : Finset ι) (α : ℝ) :
    markWeight α (splice D U V) * markWeight α (splice D V U) = markWeight α U * markWeight α V := by
  have hc : (splice D U V).card + (splice D V U).card = U.card + V.card := by
    rw [card_splice,card_splice,inter_comm D U,inter_comm D V]
    have hu := card_inter_add_card_sdiff U D
    have hv := card_inter_add_card_sdiff V D
    omega
  have hu := card_le_univ U
  have hv := card_le_univ V
  have hw := card_le_univ (splice D U V)
  have hz := card_le_univ (splice D V U)
  unfold markWeight
  rw [mul_mul_mul_comm,mul_mul_mul_comm (α ^ U.card),← pow_add,← pow_add,← pow_add,← pow_add,hc]
  congr 2 <;> omega

lemma resample (D : Finset ι) (α : ℝ) (F : Finset ι → Finset ι → ℝ) :
    avg (markWeight α) (fun U => avg (markWeight α) (fun V => F (splice D U V) (splice D V U))) =
      avg (markWeight α) (fun U => avg (markWeight α) (F U)) := by
  let e := (invol D).toPerm
  have he := Equiv.sum_comp e (fun w => markWeight α w.1 * markWeight α w.2 * F w.1 w.2)
  simp only [Fintype.sum_prod_type,e,Function.Involutive.coe_toPerm,mix,splice_weight] at he
  simp only [avg,Finset.mul_sum,← mul_assoc]
  exact he

end Bulk.Sail

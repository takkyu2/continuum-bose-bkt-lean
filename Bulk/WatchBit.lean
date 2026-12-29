module

public import Bulk.WatchTail

/-! # Single bits and local collisions among the marked labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Watch
open Finset Wire Sail Classical
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Type} {n m k r : ℕ}
    {π : Perm ι} {i j l : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}


lemma bit (hw : UnitLaw (markWeight α (ι:=ι))) (i : ι) :
    chance (markWeight α) (fun V => i ∈ V) = α := by
  have he : chance (markWeight α) (fun V => i ∉ V) = 1-α := by
    simpa using no_bit α {i}
  unfold chance at *
  simp_rw [mark_not] at he
  rw [avg_sub,hw.const] at he
  linarith

lemma bit_reads (i : ι) : Reads {i} (fun U => mark (i ∈ U)) := by
  intro U V h;simp only [h i (mem_singleton_self _)]

lemma pair (hw : UnitLaw (markWeight α (ι:=ι))) (he : i ≠ j) :
    chance (markWeight α) (fun V => i ∈ V ∧ j ∈ V) = α^2 := by
  simp only [chance,mark_and]
  rw [Sail.independent hw (bit_reads i) (bit_reads j) (by simp [he])]
  exact congrArg₂ (· * ·) (bit hw i) (bit hw j) |>.trans (sq α).symm

def collision (D : ι → Finset ι) (i : ι) (U : Finset ι) :=
  i ∈ U ∧ ∃ l ∈ D i, i ≠ l ∧ l ∈ U

lemma collision_le (hw : UnitLaw (markWeight α (ι:=ι))) (D : ι → Finset ι) (i : ι) :
    chance (markWeight α) (collision D i) ≤ (D i).card*α^2 := by
  refine le_trans (hw.union_est (s:=D i \ {i}) (fun j V => i ∈ V ∧ j ∈ V)
    (by rintro U ⟨hi,j,hj,he,hj'⟩;exact ⟨j,by simp [hj,he.symm],hi,hj'⟩)) ?_
  have hh (j) (hj : j ∈ D i \ {i}) : i ≠ j := by
    have := (mem_sdiff.mp hj).2;simpa [ne_comm] using this
  rw [sum_congr rfl (fun j hj => pair hw (hh j hj)),sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) (sq_nonneg _)

end Bulk.Watch

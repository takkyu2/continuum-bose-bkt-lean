module

public import Bulk.SailInterval
public import Bulk.SailTest

/-! # A successful test cannot create additional overlapping successes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sail
open Finset Wire Classical
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t : ℕ}
    {π τ σ : Perm ι} {i l j : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}

def hits (π : Perm ι) (k : ℕ) (S U : Finset ι) := S ∩ starts π k U

lemma agree (π : Perm ι) (k : ℕ) (i : ι) (U V : Finset ι) :
    Start π k (splice (arc π k i) U V) i ↔ Start π k U i :=
  test_read _ _ _ _ _ fun _ hj => splice_in hj

lemma smaller (h : i ∉ S) (hi : Start π k U i) (V : Finset ι) :
    hits π k S (splice (arc π k i) U V) ⊆ hits π k S V := by
  intro j hj
  obtain ⟨hjS,hj⟩ := mem_inter.mp hj
  have hu := (agree _ _ _ _ V).mpr hi
  have hv := mem_starts.mp hj
  have hd := exclusion hu hv (fun he => h (he.symm ▸ hjS))
  refine mem_inter.mpr ⟨hjS,mem_starts.mpr ((test_read _ _ _ _ V ?_).mp hv)⟩
  exact fun l hl => splice_out (Finset.disjoint_right.mp hd hl)

def decay (π : Perm ι) (k : ℕ) (S U : Finset ι) :=
  Real.exp (-(hits π k S U).card : ℝ)

lemma tilt (h : i ∉ S) (π : Perm ι) (k : ℕ) (U V : Finset ι) :
    mark (Start π k U i) * decay π k S V ≤
      mark (Start π k (splice (arc π k i) U V) i) * decay π k S (splice (arc π k i) U V) := by
  rw [agree]
  by_cases hi : Start π k U i
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (Nat.cast_le.mpr (card_le_card (smaller h hi V))))) (mark_nn _)
  simp [hi]

lemma tilt_avg (hw : UnitLaw (markWeight α (ι:=ι))) (h : i ∉ S) (π : Perm ι) (k : ℕ) :
    chance (markWeight α) (fun U => Start π k U i) * avg (markWeight α) (decay π k S) ≤
      avg (markWeight α) (fun U => mark (Start π k U i) * decay π k S U) := by
  have hh := hw.mono (fun U => hw.mono (fun V => tilt h π k U V))
  rw [resample (arc π k i) α (fun U _ => mark (Start π k U i)*decay π k S U)] at hh
  simp only [hw.const,avg_left,avg_right] at hh
  exact hh

end Bulk.Sail

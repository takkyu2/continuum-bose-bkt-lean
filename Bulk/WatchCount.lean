module

public import Bulk.GateBound

/-! # Counting marked events on disjoint sets of independent bits -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Watch
open Finset Wire Sail Classical
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Type} {n m k r : ℕ}
    {π : Perm ι} {i j l : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}


def selected (S : Finset σ) (P : σ → Finset ι → Prop) (U : Finset ι) :=
  S.filter fun i => P i U

def expMark (P : Finset ι → Prop) (U : Finset ι) := Real.exp (mark (P U))

omit [DecidableEq ι] in
lemma exp_avg (h : UnitLaw (markWeight α (ι:=ι))) (P : Finset ι → Prop) :
    avg (markWeight α) (expMark P) ≤ Real.exp (Real.exp 1 * chance (markWeight α) P) := by
  have he (U) : expMark P U ≤ 1 + Real.exp 1 * mark (P U) := by
    unfold expMark
    by_cases h : P U
    · rw [mark_true h];linarith
    rw [mark_false h];simp
  refine (h.mono he).trans ?_
  rw [avg_add,h.const,avg_left,add_comm]
  exact Real.add_one_le_exp _

omit [Fintype ι] in
lemma exp_reads {P : Finset ι → Prop} (h : ∀ U V, (∀ i ∈ S, i ∈ U ↔ i ∈ V) → (P U ↔ P V)) :
    Reads S (expMark P) := by
  intro U V he
  simp [expMark,h U V he]

omit [Fintype ι] in
lemma product_reads {A : Finset σ} {F : σ → Finset ι → ℝ} {D : σ → Finset ι}
    (h : ∀ i ∈ A, Reads (D i) (F i)) :
    Reads (A.biUnion D) (fun U => ∏ i ∈ A, F i U) := by
  intro U V he
  exact prod_congr rfl fun i hi => h i hi U V fun j hj => he j (mem_biUnion.mpr ⟨i,hi,hj⟩)

end Bulk.Watch

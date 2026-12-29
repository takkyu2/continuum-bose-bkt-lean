module

public import Bulk.HalfWideTrace
public import Bulk.SurfRow

/-! # The first connection from an open end -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Half
open scoped ENNReal Nat
variable {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν] {n : ℕ}

abbrev Vec (S : Type) (n : ℕ) := Fin n → S

def put (a : S) (X : Vec S n) : Vec S (n+1) := Fin.cons a X

@[simp] lemma put_zero (a : S) (X : Vec S n) : put a X 0 = a := Fin.cons_zero ..
@[simp] lemma put_succ (a : S) (X : Vec S n) (i : Fin n) : put a X i.succ = X i :=
  Fin.cons_succ ..
@[simp] lemma drop_put (a : S) (X : Vec S n) : drop (put a X) = X := by funext; simp [drop]

@[fun_prop] lemma put_meas {Ω : Type} [MeasurableSpace Ω] {f : Ω → S} {g : Ω → Vec S n}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun w => put (f w) (g w) := by
  apply measurable_pi_lambda
  intro i
  cases i using Fin.cases with
  | zero => simpa using hf
  | succ i => simpa [Function.comp_def] using (measurable_pi_apply i).comp hg

abbrev TraceFn (S : Type) (n : ℕ) := Vec S n → S → Vec S n → ℝ≥0∞
def stable (F : TraceFn S n) :=
  ∀ (e : Perm (Fin n)) X z Y, F (X ∘ e) z (Y ∘ e) = F X z Y

def sumEnd (F : TraceFn S n) (X : Vec S n) (z : S) (Y : Vec S n) :=
  ∑ π : Perm (Fin n), F X z (Y ∘ π)

variable {F : TraceFn S n}

lemma symmetric (h : stable F) (e : Perm (Fin n)) (X : Vec S n) (z : S) (Y : Vec S n) :
    sumEnd F (X ∘ e) z (Y ∘ e) = sumEnd F X z Y := by
  rw [sumEnd,sumEnd,← Equiv.sum_comp e.symm.permCongr]
  refine sum_congr rfl fun π _ => ?_
  have hy : (Y ∘ e) ∘ e.symm.permCongr π = (Y ∘ π) ∘ e := by
    funext i; simp
  rw [hy,h]

def advance (F : TraceFn S (n+1)) (z : S) : TraceFn S n :=
  fun X a Y => F (put z X) z (put a Y)

def extend (e : Perm (Fin n)) := Perm.decomposeFin.symm (0,e)
lemma extend_put (e : Perm (Fin n)) (x : S) (X : Vec S n) :
    put x X ∘ extend e = put x (X ∘ e) := by
  funext i; cases i using Fin.cases <;> simp [extend]

lemma stable.next {F : TraceFn S (n+1)} (h : stable F) (z : S) : stable (advance F z) := by
  intro e X a Y
  rw [advance,← extend_put,← extend_put,h]; rfl

end Bulk.Cove

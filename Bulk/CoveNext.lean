module

public import Bulk.CoveSort

/-! # Integrating the first free endpoint -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Half
open scoped ENNReal Nat
variable {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν] {n : ℕ}

def nice (F : TraceFn S n) := Measurable fun p : Vec S n × S × Vec S n => F p.1 p.2.1 p.2.2

variable {F : TraceFn S n}

lemma nice.apply (h : nice F) {Ω : Type} [MeasurableSpace Ω]
    {f : Ω → Vec S n} {g : Ω → S} {a : Ω → Vec S n}
    (hf : Measurable f) (hg : Measurable g) (ha : Measurable a) :
    Measurable fun w => F (f w) (g w) (a w) :=
  Measurable.comp h (hf.prodMk (hg.prodMk ha))

lemma nice.next {F : TraceFn S (n+1)} (h : nice F) (z : S) : nice (advance F z) :=
  h.apply (by fun_prop) measurable_const (by fun_prop)

lemma nice.endAt (h : nice F) (y : S) (p : Fin (n+1)) : Measurable (Cove.endAt F y p) := by
  unfold Cove.endAt sumEnd
  exact Finset.measurable_sum _ fun π _ => h.apply measurable_id (by fun_prop) (by fun_prop)

lemma onward (F : TraceFn S (n+1)) (z y : S) (X : Vec S n) :
    endAt F y (0 : Fin (n+1)).succ (put z X) = terms (advance F z) y X := by
  have he : Function.update (put z X) 0 y = put y X := by
    funext i; cases i using Fin.cases <;> simp
  rw [endAt,jump,he,put_succ,put_zero,sumEnd,terms]
  refine sum_congr rfl fun π _ => ?_
  have hg : put (put y X (π 0)) (drop (put y X ∘ π)) = put y X ∘ π := by
    funext i; cases i using Fin.cases <;> simp [drop]
  rw [advance,hg]

end Bulk.Cove

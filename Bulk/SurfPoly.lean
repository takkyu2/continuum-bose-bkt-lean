module

public import Bulk.SurfMix

/-! # Generating polynomial of the subsets on which a constant orbital is inserted -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset
open scoped ENNReal Nat
variable {ι S Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S] [MeasurableSpace Ω]
  {ν : Measure S} [IsProbabilityMeasure ν] {μ : Measure Ω} [SigmaFinite μ]
  {A B : Finset ι} {c u : ℝ≥0∞}

def poly (c : ℝ≥0∞) (U : Finset ι) (F : Finset ι → ℝ≥0∞) :=
  ∑ A ∈ U.powerset, c ^ A.card * F A

lemma poly_add (F G : Finset ι → ℝ≥0∞) (U : Finset ι) :
    poly c U (fun A => F A + G A) = poly c U F + poly c U G := by
  simp only [poly,mul_add,sum_add_distrib]

lemma poly_mul (F : Finset ι → ℝ≥0∞) (U : Finset ι) (a : ℝ≥0∞) :
    poly c U (fun A => a * F A) = a * poly c U F := by
  rw [poly,poly,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma poly_insert {i : ι} (hi : i ∉ A) (F : Finset ι → ℝ≥0∞) :
    poly c (insert i A) F = c * poly c A (fun S => F (insert i S)) + poly c A F := by
  rw [poly,sum_powerset_insert hi,add_comm,poly,poly,Finset.mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun S hS => ?_) rfl
  have hn : i ∉ S := fun h => hi (mem_powerset.mp hS h)
  rw [card_insert_of_notMem hn,pow_succ',mul_assoc]

lemma union_poly (U : Finset ι) (F : Finset ι → ℝ≥0∞) :
    poly c U (fun A => poly c U (fun B => F (A ∪ B))) = poly (2*c+c^2) U F := by
  induction U using Finset.induction_on generalizing F with
  | empty => simp [poly]
  | @insert i U hi ih =>
    rw [poly_insert hi,poly_insert hi F]
    simp_rw [poly_insert hi,insert_union,union_insert,insert_idem]
    rw [poly_add,poly_mul,poly_add,poly_mul]
    have h := ih (fun T => F (insert i T))
    rw [h,ih F]
    ring

end Bulk.Surf

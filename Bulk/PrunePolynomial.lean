module

public import Bulk.ChoiceMarginal

/-! # Signed deletion polynomial for a finite partition function -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Prune

open MeasureTheory Set
open scoped ENNReal

variable {ι : Type} [DecidableEq ι]

def poly (q : ι → ℝ) (Z : Finset ι → ℝ) (U : Finset ι) : ℝ :=
  ∑ D ∈ U.powerset, (∏ i ∈ D, -q i) * Z (U \ D)

variable {q q' : ι → ℝ} {Z Z' : Finset ι → ℝ} {i : ι} {U : Finset ι}

@[simp] lemma poly_empty (q : ι → ℝ) (Z : Finset ι → ℝ) : poly q Z ∅ = Z ∅ := by
  simp [poly]

lemma poly_congr (hq : ∀ i ∈ U, q i = q' i) (hz : ∀ S ⊆ U, Z S = Z' S) :
    poly q Z U = poly q' Z' U := by
  refine Finset.sum_congr rfl fun D hD => congrArg₂ (· * ·) ?_ (hz _ Finset.sdiff_subset)
  exact Finset.prod_congr rfl fun i hi => congrArg Neg.neg (hq i (Finset.mem_powerset.mp hD hi))

lemma poly_insert (q : ι → ℝ) (Z : Finset ι → ℝ) (hi : i ∉ U) :
    poly q Z (insert i U) = poly q (fun S => Z (insert i S)) U - q i * poly q Z U := by
  unfold poly
  rw [Finset.sum_powerset_insert hi, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun D hD => ?_)
    (Finset.sum_congr rfl fun D hD => ?_)
  · have hn : i ∉ D := fun h => hi (Finset.mem_powerset.mp hD h)
    rw [show insert i U \ D = insert i (U \ D) by ext; simp; grind]
  · have hn : i ∉ D := fun h => hi (Finset.mem_powerset.mp hD h)
    rw [Finset.prod_insert hn, mul_assoc,
        show insert i U \ insert i D = U \ D by ext; simp; grind]

lemma poly_zero (Z : Finset ι → ℝ) (U : Finset ι) : poly 0 Z U = Z U := by
  induction U using Finset.induction_on generalizing Z with
  | empty => simp
  | @insert i U hi ih => simp [poly_insert _ _ hi, ih]

lemma poly_change (hi : i ∈ U) (he : ∀ j ∈ U, j ≠ i → q' j = q j) :
    poly q' Z U = poly q Z U - (q' i - q i) * poly q Z (U.erase i) := by
  have hc (Y : Finset ι → ℝ) : poly q' Y (U.erase i) = poly q Y (U.erase i) :=
    poly_congr (fun j hj => he j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
      (fun _ _ => rfl)
  conv_lhs => rw [← Finset.insert_erase hi, poly_insert _ _ (Finset.notMem_erase _ _),hc,hc]
  conv_rhs => lhs; rw [← Finset.insert_erase hi, poly_insert _ _ (Finset.notMem_erase _ _)]
  ring

end Bulk.Prune

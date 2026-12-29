module

public import Bulk.PrunePolynomial
public import Bulk.RouteDraw

/-! # Deletion expansion for correlated four-way marks -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Prune

open MeasureTheory Set
open scoped ENNReal

variable {ι : Type} [DecidableEq ι]

open Route Wire Classical
variable {Z : Finset ι → ℝ} {w : ι → Paint → ℝ} {U : Finset ι} {i : ι}

def omitCost (w : ι → Paint → ℝ) (i : ι) := 1 - w i none

def factor (w : ι → Paint → ℝ) (D : Finset ι) (i : ι) (a : Paint) :=
  if i ∈ D then w i a - (if a = none then 1 else 0) else (if a = none then 1 else 0)

def marks (Z : Finset ι → ℝ) (w : ι → Paint → ℝ) (U : Finset ι) (a : ι → Paint) :=
  ∑ D ∈ U.powerset, Z (U \ D) * ∏ i ∈ U, factor w D i (a i)

lemma marks_insert (Z : Finset ι → ℝ) (w : ι → Paint → ℝ) (a : ι → Paint) (hi : i ∉ U) :
    marks Z w (insert i U) a =
      (if a i = none then 1 else 0) * marks (fun S => Z (insert i S)) w U a +
      (w i (a i) - (if a i = none then 1 else 0)) * marks Z w U a := by
  have hau (D : Finset ι) :
      ∏ j ∈ U, factor w (insert i D) j (a j) = ∏ j ∈ U, factor w D j (a j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [factor, show j ≠ i by grind]
  unfold marks
  rw [Finset.sum_powerset_insert hi,Finset.mul_sum,Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun D hD => ?_)
    (Finset.sum_congr rfl fun D _ => ?_)
  · have hn : i ∉ D := fun h => hi (Finset.mem_powerset.mp hD h)
    dsimp only
    rw [Finset.prod_insert hi,show insert i U \ D = insert i (U \ D) by ext; simp;grind,
      mul_left_comm,factor,if_neg hn]
  · rw [Finset.prod_insert hi,hau,
      show insert i U \ insert i D = U \ D by ext;simp;grind,
      mul_left_comm,factor,if_pos (Finset.mem_insert_self _ _)]

lemma marks_eq (Z : Finset ι → ℝ) (w : ι → Paint → ℝ) (a : ι → Paint) (U : Finset ι) :
    marks Z w U a = (∏ i ∈ U.filter (fun j => a j ≠ none), w i (a i)) *
      poly (omitCost w) Z (U.filter fun j => a j = none) := by
  induction U using Finset.induction_on generalizing Z with
  | empty => simp [marks]
  | @insert i U hi ih =>
    rw [marks_insert Z w a hi,ih,ih,Finset.filter_insert,Finset.filter_insert]
    have h1 (f : ι → Prop) [DecidablePred f] : i ∉ U.filter f := fun h => hi (Finset.mem_filter.mp h).1
    by_cases ha : a i = none
    · simp only [ha,ne_eq,not_true_eq_false,if_false,if_true,one_mul,poly_insert _ _ (h1 _)]
      unfold omitCost
      ring
    · simp [ha, Finset.prod_insert (h1 _),mul_assoc]

lemma factor_mean (w : ι → Paint → ℝ) (D : Finset ι) (i : ι) {f : Paint → ℝ}
    (hf : f none = 1) : avg (factor w D i) f =
      if i ∈ D then -(1 - avg (w i) f) else 1 := by
  by_cases hi : i ∈ D
  · simp [avg,factor,hi,sub_mul, Finset.sum_sub_distrib,hf]
  · simp [avg,factor,hi,hf]

variable [Fintype ι]

lemma marks_avg (Z : Finset ι → ℝ) (w f : ι → Paint → ℝ) (hf : ∀ i, f i none = 1) :
    avg (marks Z w .univ) (draw f) =
      poly (fun i => 1 - avg (w i) (f i)) Z .univ := by
  unfold avg marks
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  change Z _ * avg (draw (factor w D)) (draw f) = _
  rw [draw_prod]
  simp_rw [fun i => factor_mean w D i (hf i)]
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,mul_comm]
  rfl

end Bulk.Prune

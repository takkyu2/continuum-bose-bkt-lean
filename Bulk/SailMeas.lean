module

public import Bulk.SailChoose

/-! # Measurability of separated subsets on the two sides -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sail
open Finset Wire Classical
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t : ℕ}
    {π τ σ : Perm ι} {i l j : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}
open Shoal Tide Cove Basin MeasureTheory Filter Topology
variable {L R d T u c : ℝ} {O : Fin m → Space} {P : Vec Space n} {ρ : Perm (Fin n)}
    {v : Space → ℝ≥0∞} {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

lemma many_meas (L R b x : ℝ) (O : Fin m → Space) (D : Finset (Fin n)) :
    MeasurableSet {P | Many L R b x O P D} := by
  unfold Many
  rw [Set.setOf_exists]
  refine MeasurableSet.iUnion fun S => ?_
  rw [Set.setOf_and,Set.setOf_and]
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
  refine Survive.measurableSet_forall_mem S fun i => ?_
  rw [Set.setOf_and,Set.setOf_exists]
  apply MeasurableSet.inter
  · refine MeasurableSet.iUnion fun j => ?_
    exact measurableSet_lt ((Choice.measurable_torusNorm L).comp
      (f:=fun P : Vec Space n => P i - O j) (by fun_prop)) measurable_const
  refine Survive.measurableSet_forall_mem S fun j => ?_
  by_cases h : i = j
  · simp [h]
  simp only [h,true_implies,ne_eq,not_false_eq_true]
  exact measurableSet_le measurable_const ((Choice.measurable_torusNorm L).comp
    (f:=fun P : Vec Space n => P j - P i) (by fun_prop))

lemma failure_meas (L R b x : ℝ) (O : Fin m → Space) (k : ℕ) (ρ : Perm (Fin n))
    (U : Finset (Fin n)) :
    MeasurableSet {P | Failure L R b x O k ρ P U} := by
  rw [show {P | Failure L R b x O k ρ P U} =
    {P | ¬Many L R b x O P (starts ρ k U) ∨ ¬Many L R b x O P (arrivals ρ k U)} by rfl, Set.setOf_or]
  exact (many_meas _ _ _ _ _ _).compl.union (many_meas _ _ _ _ _ _).compl

def fee (L R b x α : ℝ) (O : Fin m → Space) (k : ℕ) (ρ : Perm (Fin n)) (P : Vec Space n) :=
  ENNReal.ofReal (chance (markWeight α) (Failure L R b x O k ρ P))

lemma fee_meas (L R b x α : ℝ) (O : Fin m → Space) (k : ℕ) (ρ : Perm (Fin n)) :
    Measurable (fee L R b x α O k ρ) := by
  unfold fee chance avg mark
  apply Measurable.ennreal_ofReal
  refine Finset.measurable_sum _ fun U _ => ?_
  exact measurable_const.mul (Measurable.ite (failure_meas _ _ _ _ _ _ _ U)
    measurable_const measurable_const)

end Bulk.Sail

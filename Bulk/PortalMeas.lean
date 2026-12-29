module

public import Bulk.PortalPeak

/-! # Detecting the unique class of an open string -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Portal
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}


open Survive (measurableSet_forall_fin measurableSet_forall_mem)
open Quay (constant distance)

lemma partial_meas (L h r s H b D : ℝ) (k : ℕ) (W : Finset (Fin n))
    (π : Perm (Fin n)) (w : Fin n) (I : Finset (Fin n)) :
    MeasurableSet {P : Paths n j | Partial L h r s H b D k W π P w I} := by
  simp only [Partial,Set.setOf_and]
  refine (constant _).inter ((constant _).inter (measurableSet_forall_mem (I.erase w) fun i => ?_))
  have hs : Measurable (fun P : Paths n j => start P i) := by unfold Gate.start;fun_prop
  have ht : Measurable (fun P : Paths n j => stop π P (k+1) i) := by unfold stop;fun_prop
  have he : Measurable (listOut (j:=j) (spare π k I)) := by unfold listOut;fun_prop
  have hp : Measurable (fun P : Paths n j => strip π k P i) := by unfold strip;fun_prop
  simp only [pass_iff,Set.setOf_and,fee_list]
  exact (light_meas ..).inter ((inside_meas hs hp _ _).inter
    ((measurableSet_le (distance ht hs _) measurable_const).inter
      ((measurableSet_le (hazard_meas hs he _ _ _ _) measurable_const).inter
        (measurableSet_le (hazard_meas ht he _ _ _ _) measurable_const))))

lemma largest_meas (L h r s H b D : ℝ) (k : ℕ) (W : Finset (Fin n))
    (π : Perm (Fin n)) (w : Fin n) (G : Finset (Fin n)) :
    MeasurableSet {P : Paths n j | Largest L h r s H b D k W π P w G} := by
  rw [show {P : Paths n j | Largest L h r s H b D k W π P w G} =
    {P | Partial L h r s H b D k W π P w G} ∩
    {P | ∀ I, Partial L h r s H b D k W π P w I → I ⊆ G} from rfl]
  refine (partial_meas ..).inter (measurableSet_forall_fin fun I => ?_)
  by_cases hh : I ⊆ G
  · simp [hh]
  simp only [hh,imp_false]
  exact (partial_meas (j:=j) L h r s H b D k W π w I).compl

end Bulk.Portal

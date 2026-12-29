module

public import Bulk.YardDetect

/-! # A measurable partition into maximal movable sets -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Yard
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}


open Survive (measurableSet_forall_fin measurableSet_forall_mem)
open Quay (constant distance)

lemma pass_iff : Pass L h r s H b D k W π P I i ↔
    Road.Light L r b D π P (k+1) W i ∧ Inside L r (start P i) (strip π k P i) ∧
    torusNorm L (stop π P (k+1) i-start P i) ≤ s*√(((k+1:ℕ):ℝ)*duration h j) ∧
    fee L h r k (start P i) P (spare π k I) ≤ H ∧
    fee L h r k (stop π P (k+1) i) P (spare π k I) ≤ H := by
  constructor
  · exact fun h => ⟨h.light,h.inside,h.near,h.first,h.last⟩
  rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

lemma admit_meas (L h r s H b D : ℝ) (k : ℕ) (W : Finset (Fin n))
    (π : Perm (Fin n)) (I : Finset (Fin n)) :
    MeasurableSet {P : Paths n j | Admit L h r s H b D k W π P I} := by
  refine measurableSet_forall_mem I fun i => ?_
  have hs : Measurable (fun P : Paths n j => start P i) := by unfold Gate.start;fun_prop
  have ht : Measurable (fun P : Paths n j => stop π P (k+1) i) := by unfold stop;fun_prop
  have he : Measurable (listOut (j:=j) (spare π k I)) := by unfold listOut;fun_prop
  have hp : Measurable (fun P : Paths n j => strip π k P i) := by unfold strip;fun_prop
  simp only [pass_iff,Set.setOf_and,fee_list]
  exact (light_meas ..).inter ((inside_meas hs hp _ _).inter
    ((measurableSet_le (distance ht hs _) measurable_const).inter
      ((measurableSet_le (hazard_meas hs he _ _ _ _) measurable_const).inter
        (measurableSet_le (hazard_meas ht he _ _ _ _) measurable_const))))

lemma peak_meas (L h r s H b D : ℝ) (k : ℕ) (W : Finset (Fin n))
    (π : Perm (Fin n)) (G : Finset (Fin n)) :
    MeasurableSet {P : Paths n j | Peak L h r s H b D k W π P G} := by
  rw [show {P : Paths n j | Peak L h r s H b D k W π P G} =
    {P | Admit L h r s H b D k W π P G} ∩
    {P | ∀ I, Admit L h r s H b D k W π P I → I ⊆ G} from rfl]
  refine (admit_meas ..).inter (measurableSet_forall_fin fun I => ?_)
  by_cases hh : I ⊆ G
  · simp [hh]
  simp only [hh,imp_false]
  exact (admit_meas (j:=j) L h r s H b D k W π I).compl

end Bulk.Yard

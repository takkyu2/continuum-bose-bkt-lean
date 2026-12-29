module

public import Bulk.PruneIntegral

/-! # Insert the last midpoint after fixing all others -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Prune
open Classical MeasureTheory
open scoped ENNReal

variable {ι : Type} [DecidableEq ι] {U S : Finset ι} {i j : ι}
  {M : Model ι} {A : ι → Set Space}


open Set

def Model.free (M : Model ι) (A : ι → Set Space) (U : Finset ι) (i : ι) (y : ι → Space) :=
  A i ∩ ⋂ j ∈ U, M.safe j (y j) i

lemma Model.meas_free (hA : ∀ j, MeasurableSet (A j)) (U : Finset ι) (i : ι) (y : ι → Space) :
    MeasurableSet (M.free A U i y) :=
  (hA i).inter (.biInter (Finset.countable_toSet U) fun j _ => M.meas_safe j (y j) i)

lemma Model.add_point (hi : i ∉ U) (y : ι → Space) (x : Space) :
    Function.update y i x ∈ M.event (insert i U) A ↔
      y ∈ M.event U A ∧ x ∈ M.free A U i y := by
  have hh (j) (hj : j ∈ U) : j ≠ i := by rintro rfl; exact hi hj
  have he (j) (hj : j ∈ U) : Function.update y i x j = y j :=
    Function.update_of_ne (hh j hj) _ _
  simp only [event,free,mem_ofPred_eq,Finset.forall_mem_insert,Function.update_self,
    mem_inter_iff,mem_iInter]
  constructor
  · rintro ⟨⟨hx,hy⟩,⟨-,_⟩,hu⟩
    refine ⟨⟨fun j hj => ?_,fun j hj k hk h => ?_⟩,hx,fun j hj => ?_⟩
    · rw [← he j hj]; exact hy _ hj
    · rw [← he j hj,← he k hk]
      exact (hu j hj).2 k hk h
    · rw [← he j hj]
      exact (hu j hj).1 (hh j hj)
  · rintro ⟨⟨hy,hz⟩,hx,hs⟩
    refine ⟨⟨hx,fun j hj => ?_⟩,⟨fun h => (h rfl).elim,fun j hj _ => ?_⟩,
      fun j hj => ⟨fun _ => ?_,fun k hk h => ?_⟩⟩
    · rw [he j hj]; exact hy _ hj
    · rw [he j hj]; exact (M.symm _ _ _ _).mpr (hs j hj)
    · rw [he j hj]; exact hs j hj
    · rw [he j hj,he k hk]; exact hz j hj k hk h

lemma Model.last (hA : ∀ j, MeasurableSet (A j)) (hi : i ∉ U) :
    M.raw (insert i U) A =
      lmarginal M.μ U ((M.event U A).indicator fun y => M.μ i (M.free A U i y)) 0 := by
  rw [Model.raw,lmarginal_insert' _ (measurable_one.indicator (M.meas_event _ hA)) hi]
  refine congrArg (fun f => lmarginal M.μ U f 0) (funext fun y => ?_)
  by_cases hy : y ∈ M.event U A
  · rw [indicator_of_mem hy,← lintegral_indicator_one (M.meas_free hA U i y)]
    exact lintegral_congr fun x => by simp [indicator,M.add_point hi,hy]
  · simp [indicator,M.add_point hi,hy]

end Bulk.Prune

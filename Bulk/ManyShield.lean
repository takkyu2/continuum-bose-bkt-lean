module

public import Bulk.ManySupply
public import Bulk.PruneSymmetry

/-! # Rank statistics — The winding trace can retain the interaction of bare rows -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Many

open Flock (ranked ranked_nn powerR_sum ProgramR)
open Surge
variable {zRank : ℕ} [NeZero zRank]

open MeasureTheory Set Classical Block Wire Bulk.Prune Route Route.Table
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : Table ι} {g : D.Gas} {r p : ℝ} {b m k M : ℕ}

theorem shadow [Nonempty ι] (h : Small g r) (hh : ProgramR zRank b m k) (hc : Sound b k p)
    (F : Perm ι → Point → Prop) (ht : Tail m M r p)
    (hs : ∀ π, ∀ z ∈ region b (height k), ¬F π z → D.Supply M π z) :
    (∑ π, g.total π) * ENNReal.ofReal (stake b m k) ≤
      (∑ π, g.total π * ENNReal.ofReal (ranked zRank π)) +
      ∑ U ∈ (region b (height k)).powerset, levy b m k p U *
        ∑ π, (if ∀ z ∈ U, F π z then g.total π else 0) := by
  choose a ha he using h.joint
  have he' : jointMeasure g.total a = g.weight r := funext fun t => he _ _
  refine supply_charge hh hc F ha (by rw [he'];exact g.symmetric r)
    (by linarith [h.mat.le]) ht ?_
  intro π _ z hz hf
  obtain ⟨I,h1,h2,h3⟩ := hs π z hz hf
  refine ⟨I,h1,h2,fun i hi d => ?_⟩
  rw [proposal,allot,ite_eq_left (h3 i hi d)]

end Bulk.Many

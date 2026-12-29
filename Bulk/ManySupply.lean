module

public import Bulk.SurgeToll
public import Bulk.FlockProgram
public import Bulk.RouteEstimate

/-! # Rank statistics — Expected occupancy under unnormalized symmetric matching laws -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Many

open Flock (ranked ranked_nn powerR_sum ProgramR)
open Surge
variable {zRank : ℕ} [NeZero zRank]

open Block Wire Route Classical
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m t : ℕ}

theorem alternative [Nonempty ι] (h : ProgramR zRank b m t)
    {X : ι → Point} {u : State ι → ℝ≥0∞} (hu : Symmetric X u) :
    (∑ s, u s) * ENNReal.ofReal (stake b m t) ≤
      (∑ s, u s * ENNReal.ofReal (ranked zRank s.1)) +
      ∑ s, u s * ENNReal.ofReal (stake b m t * ruin b t (short m X s.2)) := by
  rw [← powerR_sum zRank hu,← Finset.sum_add_distrib,Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  by_cases hc : clear b t (adopted b m X s.2)
  · exact (ENNReal.ofReal_le_ofReal (h.power X s.1 s.2 hc)).trans le_self_add
  · change ¬clear b t (chosen b (short m X s.2)) at hc
    rw [ruin,mark_true hc,mul_one]
    exact le_add_self

variable {a : Perm ι → (ι → Paint) → ℝ} {u : Perm ι → ℝ≥0∞} {w : Perm ι → ι → Paint → ℝ} {X : ι → Point}
  {r p : ℝ} {M : ℕ}

theorem supply_charge [Nonempty ι] (h : ProgramR zRank b m t) (hc : Sound b t p) (F : Perm ι → Point → Prop)
    (hw : ∀ π, RebateLaw (w π) (a π)) (hu : Symmetric X (jointMeasure u a))
    (hr : r ≤ 1) (ht : Tail m M r p)
    (hs : ∀ π, u π ≠ 0 → ∀ z ∈ region b (height t), ¬F π z → Route.Ready X (w π) r M z) :
    (∑ π, u π) * ENNReal.ofReal (stake b m t) ≤
      (∑ π, u π * ENNReal.ofReal (ranked zRank π)) +
      ∑ U ∈ (region b (height t)).powerset, levy b m t p U *
        ∑ π, (if ∀ z ∈ U, F π z then u π else 0) := by
  have hh := alternative h hu
  simp only [State,Fintype.sum_prod_type,← Finset.sum_mul,joint_row hw] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (region b (height t)).powerset)]
  refine Finset.sum_le_sum fun π _ => ?_
  by_cases he : u π = 0
  · simp [jointMeasure,he]
  exact hc.draw X (w π) (F π) (hw π) hr ht (hs π he) (u π)

variable {D : Table ι}

theorem match_bound [Nonempty ι] (h : D.Bounded r) (hh : ProgramR zRank b m t) (hc : Sound b t p)
    (F : Perm ι → Point → Prop) (ht : Tail m M r p)
    (hs : ∀ π, D.total π ≠ 0 → ∀ z ∈ region b (height t), ¬F π z → D.Supply M π z) :
    (∑ π, D.total π) * ENNReal.ofReal (stake b m t) ≤
      (∑ π, D.total π * ENNReal.ofReal (ranked zRank π)) +
      ∑ U ∈ (region b (height t)).powerset, levy b m t p U *
        ∑ π, (if ∀ z ∈ U, F π z then D.total π else 0) := by
  refine supply_charge hh hc F (u := D.total) (w := D.law r)
    (fun π => independent (w := D.law r π) (fun i => h.unit _ _)) h.symmetric h.le ht ?_
  intro π he z hz hf
  obtain ⟨I,h1,h2,h3⟩ := hs π he z hz hf
  exact ⟨I,h1,h2,fun i hi d => h.offered (h3 i hi d)⟩

end Bulk.Many

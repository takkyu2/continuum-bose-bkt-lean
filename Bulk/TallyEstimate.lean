module

public import Bulk.TallyBound

/-! # Local supply on a chosen set of physical labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tally
open Block Wire Route Classical Sum
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ} {π α β : Perm ι}
    {W T : Finset ι} {X : ι → Point} {c : ι → Paint}
variable {a : Perm ι → (ι → Paint) → ℝ} {u : Perm ι → ℝ≥0∞} {w : Perm ι → ι → Paint → ℝ}
    {r p : ℝ} {M : ℕ}


theorem estimate [Nonempty ι] (h : Calibrated b m) (F : Perm ι → Point → Prop)
    (hw : ∀ π, RebateLaw (w π) (a π)) (hu : Symmetric X (jointMeasure u a))
    (W : Finset ι) (he : ∀ t, jointMeasure u a t ≠ 0 → painted t.2 ⊆ W)
    (hr : r ≤ 1) (hp : 0 ≤ p) (ht : Tail m M r p)
    (hs : ∀ π, u π ≠ 0 → ∀ z ∈ region b j, ¬F π z → Ready X (w π) r M z) :
    (∑ π, u π) * ENNReal.ofReal (3 * (m:ℝ) * vol b j) ≤
      (∑ π, u π * ENNReal.ofReal (score W π)) +
      ∑ U ∈ (region b j).powerset, toll b m j p U *
        ∑ π, (if ∀ z ∈ U, F π z then u π else 0) := by
  have hh := bound h j hu W he
  simp only [State,Fintype.sum_prod_type,← Finset.sum_mul,joint_row hw] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (region b j).powerset)]
  refine Finset.sum_le_sum fun π _ => ?_
  by_cases he : u π = 0
  · simp [jointMeasure,he]
  exact draw_toll X (w π) (F π) (hw π) hr hp ht (hs π he) (u π)

end Bulk.Tally

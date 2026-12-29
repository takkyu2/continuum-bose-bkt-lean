module

public import Bulk.RouteToll

/-! # The routing inequality with an error linear in the original flags -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


open scoped ENNReal

def jointMeasure (u : Perm ι → ℝ≥0∞) (a : Perm ι → (ι → Paint) → ℝ) (t : State ι) :=
  u t.1 * ENNReal.ofReal (a t.1 t.2)

def mixture (u : Perm ι → ℝ≥0∞) (w : Perm ι → ι → Paint → ℝ) :=
  jointMeasure u (fun π => draw (w π))

variable {a : Perm ι → (ι → Paint) → ℝ} {u : Perm ι → ℝ≥0∞} {w : Perm ι → ι → Paint → ℝ} {X : ι → Point}
  {r p : ℝ} {M : ℕ}

lemma joint_row (hw : ∀ π, RebateLaw (w π) (a π)) (u : Perm ι → ℝ≥0∞) (π : Perm ι) :
    (∑ c, jointMeasure u a (π,c)) = u π := by
  have h1 := (hw π).unit
  simp only [jointMeasure,← Finset.mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun c _ => h1.nn c),
    h1.prob,ENNReal.ofReal_one,mul_one]

theorem supply_bound [Nonempty ι] (h : Calibrated b m) (F : Perm ι → Point → Prop)
    (hw : ∀ π, RebateLaw (w π) (a π)) (hu : Symmetric X (jointMeasure u a))
    (hr : r ≤ 1) (hp : 0 ≤ p) (ht : Tail m M r p)
    (hs : ∀ π, u π ≠ 0 → ∀ z ∈ region b j, ¬F π z → Ready X (w π) r M z) :
    (∑ π, u π) * ENNReal.ofReal (3 * (m:ℝ) * vol b j) ≤
      (∑ π, u π * ENNReal.ofReal (longest π)) +
      ∑ U ∈ (region b j).powerset, toll b m j p U *
        ∑ π, (if ∀ z ∈ U, F π z then u π else 0) := by
  have hh := h.bound j hu
  simp only [State,Fintype.sum_prod_type,← Finset.sum_mul,joint_row hw] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (region b j).powerset)]
  refine Finset.sum_le_sum fun π _ => ?_
  by_cases he : u π = 0
  · simp [jointMeasure,he]
  exact draw_toll X (w π) (F π) (hw π) hr hp ht (hs π he) (u π)

end Bulk.Route

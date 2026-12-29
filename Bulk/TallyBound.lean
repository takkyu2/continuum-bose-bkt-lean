module

public import Bulk.TallyAverage

/-! # Lower bound for the marks present in the given configuration -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tally
open Block Wire Route Classical Sum
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ} {π α β : Perm ι}
    {W T : Finset ι} {X : ι → Point} {c : ι → Paint}


theorem bound [Nonempty ι] (h : Calibrated b m) (j : ℕ)
    {u : State ι → ℝ≥0∞} (hu : Symmetric X u) (W : Finset ι)
    (he : ∀ t, u t ≠ 0 → painted t.2 ⊆ W) :
    (∑ t, u t) * ENNReal.ofReal (3 * (m:ℝ) * vol b j) ≤
      (∑ t, u t * ENNReal.ofReal (score W t.1)) +
      ∑ t, u t * ENNReal.ofReal (4*m * deficit b m j X t.2) := by
  have hi : (∑ t, u t * ENNReal.ofReal (payout X t)) ≤
      ∑ t, u t * ENNReal.ofReal (score W t.1) := by
    rw [payout_sum hu]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases ht : u t = 0
    · simp [ht]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (score_mono (he t ht) _)) _
  refine le_trans ?_ (add_le_add hi le_rfl)
  rw [← Finset.sum_add_distrib,Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← mul_add]
  exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal (point h j X t)).trans ENNReal.ofReal_add_le) _

end Bulk.Tally

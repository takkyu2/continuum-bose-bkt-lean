module

public import Bulk.ShiftAtom

/-! # Include the origin via the pointwise Gaussian upper bound -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Classical
open scoped ENNReal
open Bulk.Cut

open Bulk.Vector Bulk.Limit Bulk.Block
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}
open Bulk.Winding Bulk.Cube Bulk.Axes
open scoped Nat
variable {z : Space} {w : Fin 3 → ℤ} {D J H t : ℝ}

theorem nonzero_target (hv : IsRepulsive v) (hL : 1 ≤ L) (hT : 0 < T)
    (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (hw : inside r w) :
    ∃ u, u ≠ 0 ∧ inside (Real.sqrt L + r) u ∧ windProb v L T n u ≤ windProb v L T n w := by
  by_cases h : w = 0
  · subst w
    let u : Fin 3 → ℤ := ![1,0,0]
    have hl : 0 < L := by linarith
    refine ⟨u,fun h => ?_,?_,(winding_gaussian hv hl hT hn u).2.trans
      (mul_le_of_le_one_left (prob_pos hv hl hT n 0) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (by positivity))))⟩
    · have := congrFun h 0
      simp [u] at this
    · have h1 : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
      intro i
      fin_cases i <;> norm_num [u] <;> linarith
  exact ⟨w,h,fun i => (hw i).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)),le_rfl⟩

end Bulk.RelayShift

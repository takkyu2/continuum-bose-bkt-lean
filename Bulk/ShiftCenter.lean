module

public import Bulk.ShiftLoss
public import Bulk.ShiftBox
public import Bulk.TwistDiagonal
public import Bulk.AxesBound

/-! # A countable list of predictions for the displacement modulo the lattice -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Classical
open scoped ENNReal
open Bulk.Cut

open Bulk.Vector Bulk.Limit Bulk.Block
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}

def center (z : Space) (L : ℝ) (A y : Fin n → Space) :=
  level z L y - level z L A - code z (fun a => ⌊level (Axes.basis a) L y⌋)

lemma measurable_center (z : Space) (L : ℝ) (A : Fin n → Space) :
    Measurable (center z L A) := by
  unfold center code
  fun_prop

lemma shift_code (z : Space) (u : Fin n → Fin 3 → ℤ) :
    projected z u = code z (∑ i, u i) := by
  simp [projected,code,Finset.sum_apply]

lemma code_add (z : Space) (u v : Fin 3 → ℤ) : code z (u+v) = code z u + code z v := by
  simp [code,mul_add,Finset.sum_add_distrib]

lemma center_invariant (z : Space) (hL : 0 < L) (A : Fin n → Space)
    (g : Move n) (y : Fin n → Space) :
    center z L A (move L g y) = center z L A y := by
  have e : (fun a => ⌊level (Axes.basis a) L (move L g y)⌋) =
      (fun a => ⌊level (Axes.basis a) L y⌋) + ∑ i, g.shift i := by
    funext a
    rw [level_move _ hL,Axes.basis_proj,← Int.cast_sum,Int.floor_add_intCast,Pi.add_apply,
      Finset.sum_apply]
  unfold center
  rw [e,code_add,level_move _ hL,shift_code]
  ring

lemma center_full (z : Space) (L : ℝ) (A : Fin n → Space)
    (g : Move n) (y : Fin n → Space) :
    ∃ i, center z L A y + code z i = level z L y - level z L A - projected z g.shift := by
  refine ⟨(fun a => ⌊level (Axes.basis a) L y⌋) - ∑ i, g.shift i,?_⟩
  have hs (a b) : code z (a-b) = code z a - code z b := by
    simp [code,mul_sub,Finset.sum_sub_distrib]
  rw [center,hs,shift_code]
  ring

end Bulk.RelayShift

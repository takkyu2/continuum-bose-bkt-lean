module

public import Bulk.CoveScale

/-! # One low increment would control the whole finite prefix to its right -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

open AddOne
variable {Z : ℕ → ℝ} {δ : ℝ}

lemma prefix_ratios (hz : ∀ i, 0 < Z i) (hs : slow Z δ (n+k+1)) (hδ : 0 ≤ δ)
    (hw : 0 ≤ w) (hn : step Z n + k*δ < Real.exp w)
    (hi : n+1 ≤ i) (hi' : i ≤ n+k+1) : Z i ≤ Real.exp (w*k) * Z (n+k+1) := by
  by_cases he : i = n+k+1
  · rw [he]
    exact le_mul_of_one_le_left (hz _).le (Real.one_le_exp_iff.mpr (by positivity))
  have hc : 0 < n+k+1-i := by omega
  have ha := left hz i hc (x:=w) (fun j hj => by
    have hu := climb hs (n:=n) (k:=i+j) (by omega) (by omega)
    refine lt_of_le_of_lt (hu.trans ?_) hn
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hδ))
  rw [Nat.add_sub_of_le hi'] at ha
  refine ha.le.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hz _).le)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hw

end Bulk.Cove

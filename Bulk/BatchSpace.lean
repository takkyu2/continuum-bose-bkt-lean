module

public import Bulk.BatchFrozen
public import Bulk.ChoiceArea

/-! # Space left by the union of earlier and later batches -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

open Bulk.Cubic
variable {m n k N K M B : ℕ} {L r s ν lam p : ℝ}
  {u : Rows n} {v : Fin k → Fin n} {h : Rows k}

theorem Fits.sparse (f : Fits (N*s) r u v h) (hK : Choice.IsSparse N K s u) :
    Choice.IsSparse N K s h := by
  intro x
  refine le_trans ?_ (hK x)
  refine Set.ncard_le_ncard_of_injOn v ?_ f.inj.injOn (Set.toFinite _)
  rintro i ⟨y,he,ht⟩
  exact ⟨y,fun hz => he (le_bot_iff.mp ((f.below _ _).trans_eq hz)),ht⟩

theorem Fits.lower (f : Fits (N*s) r u v h) (hN : 1 ≤ N)
    (hs : 0 < s) (hr : 0 < r) (hrs : r ≤ s) (hK : Choice.IsSparse N K s u)
    (hk : K * (64 * r ^ 3) ≤ ν * s ^ 3) (i : Fin k) (q : Fin 3 → ℤ)
    (hi : ENNReal.ofReal ((1-ν)*s^3) ≤
      volume {x | x ∈ planeBox s q ∧ ENNReal.ofReal (lam/s^3) ≤ u (v i) x}) :
    ENNReal.ofReal ((1-2*ν)*s^3) ≤
      volume {x | x ∈ planeBox s q ∧ ENNReal.ofReal (lam/s^3) ≤ h i x} := by
  obtain ⟨Y,hY⟩ := f.witness
  let A := Finset.univ.filter fun j => u j (Y j) ≠ 0
  have hA : ∀ j ∈ A, u j (Y j) ≠ 0 := fun _ hj => (Finset.mem_filter.mp hj).2
  have hvol := (Choice.volume_conflict_le hN hs hr hrs hK A Y hA q).trans
    (ENNReal.ofReal_le_ofReal hk)
  have hp : 0 ≤ ν * s ^ 3 := le_trans (by positivity) hk
  by_cases ht : 0 ≤ (1 - 2 * ν) * s ^ 3
  · apply (ENNReal.add_le_add_iff_left (show ENNReal.ofReal (ν*s^3) ≠ ⊤ from ENNReal.ofReal_ne_top)).mp
    rw [← ENNReal.ofReal_add hp ht,show ν*s^3 + (1-2*ν)*s^3 = (1-ν)*s^3 by ring]
    refine hi.trans ((measure_mono ?_).trans ((measure_union_le _ _).trans
      (add_le_add hvol le_rfl)))
    rintro x ⟨hx,hu⟩
    by_cases he : h i x = u (v i) x
    · exact .inr ⟨hx,he.symm ▸ hu⟩
    obtain ⟨j,_,hj,hj'⟩ := hY i x he
    exact .inl ⟨hx,j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,hj'⟩
  · simp [ENNReal.ofReal_of_nonpos (le_of_not_ge ht)]

end Bulk.Batch

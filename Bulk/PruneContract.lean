module

public import Bulk.PrunePositive

/-! # Damping one deletion parameter at a time -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Prune

open MeasureTheory Set
open scoped ENNReal

variable {ι : Type} [DecidableEq ι]

variable {M : Model ι} {c : ℝ} {δ : ι → ι → ℝ} {q : ι → ℝ}
  {U S : Finset ι} {A B : ι → Set Space} {i : ι}

lemma Valid.contract (h : Valid M c δ q A U) (hu : ∀ i, q i ≤ 1) :
    M.R q A U ≤ M.Z A U * ∏ i ∈ U, (1-q i) := by
  let p := fun (S : Finset ι) j => if j ∈ S then q j else 0
  have hv (S : Finset ι) : Valid M c δ (p S) A U :=
    h.smaller (fun j => by dsimp [p]; split; exact h.qn j;exact le_rfl)
      (fun j => by dsimp [p];split; exact le_rfl;exact h.qn j)
  have hb (S : Finset ι) (hs : S ⊆ U) :
      M.R (p S) A U ≤ M.Z A U * ∏ i ∈ S, (1-q i) := by
    induction S using Finset.induction with
    | empty =>
      rw [show p ∅ = 0 by ext;simp [p],Model.R,poly_zero,Finset.prod_empty,mul_one]
    | insert i S hi ih =>
      have hi' := hs (Finset.mem_insert_self i S)
      have he : M.R (p (insert i S)) A U =
          M.R (p S) A U - q i * M.R (p S) A (U.erase i) := by
        unfold Model.R
        rw [poly_change (q := p S) hi' (fun j _ hj => by simp [p,hj])]
        simp [p,hi]
      rw [he,Finset.prod_insert hi,mul_left_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (Finset.insert_subset_iff.mp hs).2)
        (sub_nonneg.mpr (hu i)))
      linarith [mul_le_mul_of_nonneg_left ((hv S).stable.upper i hi') (h.qn i)]
  have he : M.R q A U = M.R (p U) A U := poly_congr (fun j hj => by simp [p,hj]) fun _ _ => rfl
  exact he.le.trans (hb U (Finset.Subset.refl U))

end Bulk.Prune

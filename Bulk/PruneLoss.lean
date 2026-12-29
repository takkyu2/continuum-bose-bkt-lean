module

public import Bulk.PruneAdmissible

/-! # Response to extra obstacles, including rows of arbitrarily small mass -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Prune

open MeasureTheory Set
open scoped ENNReal

variable {ι : Type} [DecidableEq ι]

variable {M : Model ι} {c : ℝ} {δ : ι → ι → ℝ} {q : ι → ℝ}
  {U S : Finset ι} {A B : ι → Set Space} {i : ι}

lemma Valid.point (h : Valid M c δ q A U) (ih : Before M c δ q U)
    (hi : i ∈ U) {x : Space} (hx : x ∈ A i) :
    0 ≤ M.R q (M.restrict A i x) (U.erase i) ∧
    M.R q (M.restrict A i x) (U.erase i) ≤ M.R q A (U.erase i) := by
  have hf := h.freeze hi hx
  exact ⟨(ih _ (Finset.erase_ssubset hi) _ hf).nn, sub_nonneg.mp
    ((h.previous ih hi).loss _ hf (fun _ _ => inter_subset_left)).1⟩

lemma Valid.loss_site (h : Valid M c δ q A U) (ih : Before M c δ q U)
    (hb : Valid M c δ q B U) (hi : i ∈ U) (hne : ∀ j ∈ U.erase i, A j = B j)
    (hi' : B i ⊆ A i) :
    0 ≤ M.R q A U - M.R q B U ∧
      M.R q A U - M.R q B U ≤ (M.μ i).real (A i \ B i) * M.R q A (U.erase i) := by
  have he (x : Space) :
      M.R q (M.restrict B i x) (U.erase i) = M.R q (M.restrict A i x) (U.erase i) :=
    M.R_congr q fun j hj => by rw [Model.restrict,Model.restrict,hne j hj]
  let f := fun x => M.core q A i (U.erase i) x - M.core q B i (U.erase i) x
  have hm := (h.sets i).diff (hb.sets i)
  have h1 := M.core_int q h.sets (Finset.notMem_erase i U)
  have h2 := M.core_int q hb.sets (Finset.notMem_erase i U)
  have hf (x : Space) : 0 ≤ f x ∧
      f x ≤ (A i \ B i).indicator (fun _ => M.R q A (U.erase i)) x := by
    by_cases hb' : x ∈ B i
    · simp [f, Model.core, he, hb',hi' hb']
    by_cases ha : x ∈ A i
    · simpa [f, Model.core,hb',ha] using h.point ih hi ha
    simp [f, Model.core,hb',ha]
  rw [h.rec_site hi,hb.rec_site hi,← M.R_congr q hne,sub_sub_sub_cancel_right,
    ← integral_sub h1 h2,← smul_eq_mul,← integral_indicator_const _ hm]
  exact ⟨integral_nonneg fun x => (hf x).1, integral_mono (h1.sub h2)
    ((integrable_const _).indicator hm) fun x => (hf x).2⟩

lemma Valid.loss (h : Valid M c δ q A U) (ih : Before M c δ q U)
    (hb : Valid M c δ q B U) (he : ∀ i ∈ U, B i ⊆ A i) :
    0 ≤ M.R q A U - M.R q B U ∧ M.R q A U - M.R q B U ≤
      ∑ i ∈ U, (M.μ i).real (A i \ B i) * M.R q A (U.erase i) := by
  let C := fun (S : Finset ι) j => if j ∈ S then B j else A j
  have hc (S : Finset ι) (i : ι) (hi : i ∈ U) : C S i ⊆ A i := by
    dsimp [C]; split <;> simp [he i hi]
  have hv (S : Finset ι) : Valid M c δ q (C S) U := by
    refine h.between hb (fun i => ?_) (fun i hi => ?_) (hc S)
    · dsimp [C]; split <;> first | exact h.sets i | exact hb.sets i
    · dsimp [C];split <;> simp [he i hi]
  have bound (S : Finset ι) (hs : S ⊆ U) : 0 ≤ M.R q A U - M.R q (C S) U ∧
      M.R q A U - M.R q (C S) U ≤
        ∑ i ∈ S, (M.μ i).real (A i \ B i) * M.R q A (U.erase i) := by
    induction S using Finset.induction with
    | empty => simp [C]
    | insert i S hi ihS =>
      have hi' := hs (Finset.mem_insert_self i S)
      have hS := ihS (Finset.insert_subset_iff.mp hs).2
      have hh := (hv S).loss_site ih (hv (insert i S)) hi'
        (fun j hj => by simp [C,Finset.ne_of_mem_erase hj]) (by simp [C,hi,he i hi'])
      have hp : M.R q (C S) (U.erase i) ≤ M.R q A (U.erase i) :=
        sub_nonneg.mp ((h.previous ih hi').loss _ ((hv S).sub (Finset.erase_subset _ _))
          (fun j hj => hc S j (Finset.mem_of_mem_erase hj))).1
      have hq := hh.2
      rw [show C S i = A i by simp [C,hi],show C (insert i S) i = B i by simp [C]] at hq
      have hm := hq.trans (mul_le_mul_of_nonneg_left hp measureReal_nonneg)
      rw [Finset.sum_insert hi]
      exact ⟨by linarith [hh.1, hS.1], by linarith [hS.2]⟩
  rw [← M.R_congr (A := C U) (B := B) (U := U) q (fun j hj => by simp [C,hj])]
  exact bound U (Finset.Subset.refl U)

end Bulk.Prune

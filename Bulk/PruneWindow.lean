module

public import Bulk.PruneLast

/-! # Upper and lower insertion costs with arbitrary other active rows -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Prune
open Classical MeasureTheory
open scoped ENNReal

variable {ι : Type} [DecidableEq ι] {U S : Finset ι} {i j : ι}
  {M : Model ι} {A : ι → Set Space}


open Set

lemma Model.const_mass (M : Model ι) (A : ι → Set Space) (U : Finset ι) {a : ℝ} (ha : 0 ≤ a) :
    a * M.Z A U =
      (lmarginal M.μ U ((M.event U A).indicator fun _ => ENNReal.ofReal a) 0).toReal := by
  have h : ((M.event U A).indicator fun _ => ENNReal.ofReal a) =
      fun y => ENNReal.ofReal a * (M.event U A).indicator (1 : (ι → Space) → ℝ≥0∞) y := by
    funext y
    by_cases he : y ∈ M.event U A <;> simp [he]
  rw [h,Model.Z,Model.raw]
  unfold lmarginal
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha]

lemma Model.between (hA : ∀ j, MeasurableSet (A j)) (hi : i ∉ U) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ y ∈ M.event U A, a ≤ (M.μ i).real (M.free A U i y)) :
    a * M.Z A U ≤ M.Z A (insert i U) ∧
    M.Z A (insert i U) ≤ (M.μ i).real (A i) * M.Z A U := by
  have hl : lmarginal M.μ U ((M.event U A).indicator fun _ => ENNReal.ofReal a) 0 ≤
      M.raw (insert i U) A := by
    rw [M.last hA hi]
    refine lmarginal_mono (μ := M.μ) (s := U) (fun y => ?_) _
    by_cases hy : y ∈ M.event U A
    · rw [indicator_of_mem hy,indicator_of_mem hy]
      exact (ENNReal.ofReal_le_ofReal (h y hy)).trans (by
        rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)])
    simp [hy]
  have hu : M.raw (insert i U) A ≤ M.μ i (A i) * M.raw U A := by
    rw [M.last hA hi,Model.raw]
    unfold lmarginal
    rw [← lintegral_const_mul' _ _ (measure_ne_top _ _)]
    refine lintegral_mono fun w => ?_
    generalize Function.updateFinset (0 : ι → Space) U w = y
    by_cases hy : y ∈ M.event U A
    · rw [indicator_of_mem hy,indicator_of_mem hy,Pi.one_apply,mul_one]
      exact measure_mono inter_subset_left
    simp [hy]
  rw [M.const_mass A U ha]
  refine ⟨ENNReal.toReal_mono (M.finite _ _) hl,?_⟩
  simpa only [ENNReal.toReal_mul,measureReal_def,Model.Z] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (M.finite _ _)) hu

omit [DecidableEq ι] in
lemma Model.loss_bound {δ : ι → ℝ}
    (h : ∀ j ∈ U, ∀ x ∈ A j, (M.μ i).real (A i \ M.safe j x i) ≤ δ j)
    {y : ι → Space} (hy : y ∈ M.event U A) :
    (M.μ i).real (A i) ≤ (M.μ i).real (M.free A U i y) + ∑ j ∈ U, δ j := by
  have hs : A i ⊆ M.free A U i y ∪ ⋃ j ∈ U, (A i \ M.safe j (y j) i) := by
    intro x hx
    by_cases ht : ∀ j ∈ U, x ∈ M.safe j (y j) i
    · exact Or.inl ⟨hx,by simpa using ht⟩
    push Not at ht
    obtain ⟨j,hj,hn⟩ := ht
    exact Or.inr (mem_iUnion₂.mpr ⟨j,hj,hx,hn⟩)
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun j hj => h j hj _ (hy.1 j hj)))))

end Bulk.Prune

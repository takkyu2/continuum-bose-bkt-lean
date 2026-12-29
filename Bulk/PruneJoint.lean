module

public import Bulk.PruneLaw

/-! # Exact joint moments of the indicators of any prescribed set of marks -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Prune
open Bulk.Wire Bulk.Route Classical MeasureTheory
open scoped ENNReal

variable {ι : Type} [DecidableEq ι] {U S : Finset ι} {i j : ι}
  {Z : Finset ι → ℝ} {w : ι → Paint → ℝ} {d : Way} {M : Model ι} {A : ι → Set Space}


def focus (S : Finset ι) (d : Way) (u : ι → ℝ) (i : ι) (a : Paint) :=
  if i ∈ S then (if a = some d then u i else 0) else 1

lemma factor_focus (hw : ∀ i, UnitLaw (w i)) (S D : Finset ι) (d : Way) (u : ι → ℝ) (i : ι) :
    avg (factor w D i) (focus S d u i) =
    if i ∈ S then (if i ∈ D then w i (some d) * u i else 0) else
      (if i ∈ D then 0 else 1) := by
  by_cases hs : i ∈ S
  · by_cases hi : i ∈ D <;> simp [avg,focus,factor,hs,hi,mul_ite]
  have he : focus S d u i = fun _ => 1 := by funext; simp [focus,hs]
  rw [he,factor_mean w D i rfl,(hw i).const]
  simp [hs]

variable [Fintype ι]

lemma prod_focus (hw : ∀ i, UnitLaw (w i)) (S D : Finset ι) (d : Way) (u : ι → ℝ) :
    (∏ i, avg (factor w D i) (focus S d u i)) =
      if D = S then ∏ i ∈ S, w i (some d) * u i else 0 := by
  simp_rw [factor_focus hw]
  split
  next h =>
    subst D
    have he (i : ι) :
        (if i ∈ S then (if i ∈ S then w i (some d) * u i else 0) else
          (if i ∈ S then 0 else 1)) = (if i ∈ S then w i (some d) * u i else 1) := by
      by_cases hi : i ∈ S <;> simp [hi]
    simp only [he,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  next h =>
    obtain ⟨i,hi⟩ : ∃ i, ¬(i ∈ D ↔ i ∈ S) := by
      by_contra! he; exact h (Finset.ext he)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    split_ifs <;> tauto

lemma joint (Z : Finset ι → ℝ) (hw : ∀ i, UnitLaw (w i)) (S : Finset ι) (d : Way)
    (u : ι → ℝ) :
    avg (marks Z w .univ) (fun c => ∏ i ∈ S, if c i = some d then u i else 0) =
      Z (.univ \ S) * ∏ i ∈ S, w i (some d) * u i := by
  have hd : (fun c => ∏ i ∈ S, if c i = some d then u i else 0) = draw (focus S d u) := by
    funext c
    simp only [draw,focus,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [hd]
  unfold avg marks
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem S (Finset.mem_powerset.mpr (Finset.subset_univ _))]
  · simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    change Z _ * avg (draw (factor w S)) (draw (focus S d u)) = _
    rw [draw_prod,prod_focus hw,ite_eq_left rfl]
  · intro D _ h
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    change Z _ * avg (draw (factor w D)) (draw (focus S d u)) = _
    rw [draw_prod,prod_focus hw,ite_eq_right h,mul_zero]

end Bulk.Prune

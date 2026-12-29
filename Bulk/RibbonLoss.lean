module

public import Bulk.RibbonArc
public import Bulk.RibbonDraw

/-! # The expected number of conflicts in the first k steps after a mark -/

@[expose] public section
noncomputable section
open Equiv Finset
namespace Bulk.Ribbon
open Wire
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Finset ι) (π : Perm ι)
  (k : ℕ) (i : ι)

omit [Fintype ι] in
lemma retained {P : Finset ι} :
    mark (i ∈ P) ≤ mark (i ∈ active π P k) +
      ∑ j ∈ arc π k i, mark (i ∈ P) * mark (j ∈ P) := by
  by_cases h : i ∈ active π P k
  · rw [mark_true h]
    exact (mark_le _).trans (le_add_of_nonneg_right
      (sum_nonneg fun _ _ => mul_nonneg (mark_nn _) (mark_nn _)))
  simp_rw [mark_false h,zero_add,← mark_and]
  refine mark_union _ ?_
  intro hi
  have he : ¬Disjoint (arc π k i) P := fun e => h (active_mem.mpr ⟨hi,e⟩)
  obtain ⟨j,hj,hp⟩ := not_disjoint_iff.mp he
  exact ⟨j,hj,hi,hp⟩

lemma hit_avg (hl : k < (orbit π i).card) :
    rate P - k * rate P ^ 2 ≤
      avg law (fun σ => mark (i ∈ active π (draw P σ) k)) := by
  have h := (unit (ι:=ι)).mono (fun σ => retained (P:=draw P σ) π k i)
  change avg law (inside P i) ≤ avg law (fun σ => _ +
    ∑ j ∈ arc π k i, inside P i σ * inside P j σ) at h
  rw [inside_avg,avg_add,avg_sum law (arc π k i) (fun j σ =>
    inside P i σ * inside P j σ)] at h
  have hh := sum_le_sum (s:=arc π k i) (fun j hj => pair_avg P (no_early hl hj))
  rw [sum_const,nsmul_eq_mul] at hh
  have he : (arc π k i).card ≤ k := card_image_le.trans (card_range _).le
  have hg := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (sq_nonneg (rate P))
  linarith

def share (C A : Finset ι) (m : ℕ) := ((C ∩ A).card:ℝ)/m

omit [Fintype ι] in
lemma share_unit {A C : Finset ι} {m : ℕ} (hm : 0 < m) (ha : A.card ≤ m) :
    share C A m ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold share; positivity,(div_le_one (by positivity)).mpr
    (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans ha))⟩

omit [Fintype ι] in
lemma active_card (σ : Perm ι) : (active π (draw P σ) k).card ≤ P.card :=
  (card_le_card (active_sub _ _ _)).trans_eq (draw_card P σ)

omit [Fintype ι] in
lemma count_mark (C A : Finset ι) :
    ∑ i ∈ C, mark (i ∈ A) = ((C ∩ A).card:ℝ) := by
  have he (j : ι) : mark (j ∈ A) = if j ∈ A then 1 else 0 := by
    by_cases h : j ∈ A
    · rw [mark_true h,ite_eq_left h]
    rw [mark_false h,ite_eq_right h]
  simp only [he,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]

lemma share_bound (hP : 0 < P.card) (C : Finset ι) (hc : ∀ i ∈ C, k < (orbit π i).card) :
    rate C - k * rate P * rate C ≤
      avg law (fun σ => share C (active π (draw P σ) k) P.card) := by
  have h := sum_le_sum (s:=C) (fun i hi => hit_avg P π k i (hc i hi))
  rw [sum_const,nsmul_eq_mul,← avg_sum law C (fun i σ => mark (i ∈ active π (draw P σ) k))] at h
  simp only [count_mark] at h
  simp only [share,div_eq_mul_inv,avg_right]
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h
  unfold rate
  ring

end Bulk.Ribbon

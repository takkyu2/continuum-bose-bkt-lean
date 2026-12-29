module

public import Mathlib

/-! # From bounded row and column sums to disjoint pairs -/

@[expose] public section
noncomputable section
open Finset
namespace Bulk.Ribbon

variable {ι : Type} [DecidableEq ι]

def separate (a b : ι × ι) : Prop :=
  a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

omit [DecidableEq ι] in
lemma separate.symm {a b : ι × ι} (h : separate a b) : separate b a :=
  ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩

omit [DecidableEq ι] in
lemma separate.ne {a b : ι × ι} (h : separate a b) : a ≠ b :=
  fun e => h.1 (congrArg Prod.fst e)

instance (a b : ι × ι) : Decidable (separate a b) := by unfold separate; infer_instance

def footprint (p : ι × ι → ℝ) (a b : ι × ι) :=
  ((if a.1=b.1 then p b else 0) + (if a.1=b.2 then p b else 0)) +
  ((if a.2=b.1 then p b else 0) + (if a.2=b.2 then p b else 0))

lemma footprint_nn {p : ι × ι → ℝ} (hp : ∀ b, 0 ≤ p b) (a b : ι × ι) :
    0 ≤ footprint p a b := by unfold footprint; have := hp b; split_ifs <;> positivity

lemma footprint_ge {p : ι × ι → ℝ} (hp : ∀ b, 0 ≤ p b) {a b : ι × ι}
    (h : ¬separate a b) : p b ≤ footprint p a b := by
  have := hp b
  unfold footprint
  unfold separate at h
  split_ifs <;> first | linarith | tauto

variable [Fintype ι]

lemma footprint_total {p : ι × ι → ℝ}
    (hr : ∀ i, ∑ j, p (i,j) ≤ 1) (hc : ∀ j, ∑ i, p (i,j) ≤ 1) (a : ι × ι) :
    ∑ b, footprint p a b ≤ 4 := by
  have h₁ (i : ι) : (∑ b : ι × ι, if i = b.1 then p b else 0) = ∑ j, p (i,j) := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp
  have h₂ (i : ι) : (∑ b : ι × ι, if i = b.2 then p b else 0) = ∑ j, p (j,i) := by
    rw [Fintype.sum_prod_type]
    simp
  simp only [footprint,sum_add_distrib,h₁,h₂]
  linarith [hr a.1,hr a.2,hc a.1,hc a.2]

lemma greedy (p F : ι × ι → ℝ) (hp : ∀ b, 0 ≤ p b)
    (hr : ∀ i, ∑ j, p (i,j) ≤ 1) (hc : ∀ j, ∑ i, p (i,j) ≤ 1)
    (s : Finset (ι × ι)) :
    ∃ M : List (ι × ι), M.Pairwise separate ∧ (∀ a ∈ M, a ∈ s) ∧
      ∑ b ∈ s, p b * F b ≤ 4 * (M.map F).sum := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      exact ⟨[],by simp⟩
    obtain ⟨a,ha,hm⟩ := exists_max_image s F h
    rcases le_or_gt (F a) 0 with h₀|h₀
    · exact ⟨[],by simp,by simp,by
        simpa using sum_nonpos (s:=s) (fun b hb => mul_nonpos_of_nonneg_of_nonpos
          (hp b) ((hm b hb).trans h₀))⟩
    let t := s.filter (separate a)
    have hs : t ⊂ s := ⟨filter_subset _ _,fun e => (mem_filter.mp (e ha)).2.ne rfl⟩
    obtain ⟨M,hM,he,hf⟩ := ih t hs
    refine ⟨a::M,List.pairwise_cons.mpr ⟨fun b hb => (mem_filter.mp (he b hb)).2,hM⟩,
      fun b hb => ?_,?_⟩
    · rcases List.mem_cons.mp hb with rfl|hb
      · exact ha
      exact hs.1 (he _ hb)
    have h₁ (b) (hb : b ∈ s) :
        p b * F b ≤ (if separate a b then p b*F b else 0) + footprint p a b * F a := by
      split
      · exact le_add_of_nonneg_right (mul_nonneg (footprint_nn hp _ _) h₀.le)
      · rename_i h'
        rw [zero_add]
        exact (mul_le_mul_of_nonneg_left (hm _ hb) (hp b)).trans
          (mul_le_mul_of_nonneg_right (footprint_ge hp h') h₀.le)
    have hx := sum_le_sum h₁
    rw [sum_add_distrib,← sum_filter,← sum_mul] at hx
    have h₂ := (sum_le_univ_sum_of_nonneg (s:=s) (footprint_nn hp a)).trans
      (footprint_total hr hc a)
    rw [List.map_cons,List.sum_cons]
    exact hx.trans ((add_le_add hf (mul_le_mul_of_nonneg_right h₂ h₀.le)).trans_eq (by ring))

end Bulk.Ribbon

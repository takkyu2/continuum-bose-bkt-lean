module

public import Bulk.BraidTag

/-! # Collapse the doubled cycles while keeping the weights at their new endpoints -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route.Braid
open Bulk.Block Bulk.Wire Classical Sum Bulk.Net Bulk.Net.Mosaic
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}
    {X : ι → Point} {c : ι → Paint} {d : Way} {u : ι → ι → ℝ} {K B ε : ℝ}


def income (u : ι → ι → ℝ) (d : Way) (t : State ι) := ∑ i, fee u d t i

def pairs (u : ι → ι → ℝ) (d : Way) (t : State ι) := gram t.1 (fee u d t) (fee u d t)

omit [DecidableEq ι] in
lemma Pay.income_nn (h : Pay u) (d : Way) (t : State ι) : 0 ≤ income u d t :=
  Finset.sum_nonneg fun _ _ => h.fee_nn _ _ _

omit [DecidableEq ι] in
lemma pairs_nn (u : ι → ι → ℝ) (d : Way) (t : State ι) : 0 ≤ pairs u d t :=
  square _ _

omit [DecidableEq ι] in
lemma income_move (u : ι → ι → ℝ) (d : Way) (t : State ι) (α β : Perm ι) :
    (∑ s, tag u t.2 d (doubled t.1 α β) s) = income u d (move α β t) := by
  rw [Fintype.sum_sum_type,← Equiv.sum_comp α
    (fun i => tag u t.2 d (doubled t.1 α β) (inl i))]
  simp only [tag_move u d t α β]
  simp [income,tag]

omit [DecidableEq ι] in
lemma hit_move (t : State ι) (α β : Perm ι) (i k : ι) :
    hit (doubled t.1 α β) (inl (α i)) (inl (α k)) ≤ hit (move α β t).1 i k := by
  refine mark_imp fun h => ?_
  have e := collapse h
  simp only [project,Sum.elim_inl,symm_apply_apply] at e
  exact e

omit [DecidableEq ι] in
lemma sum_left (u : ι → ι → ℝ) (d : Way) (t : State ι) (α β : Perm ι)
    (v : ι ⊕ ι → ℝ) :
    (∑ s, tag u t.2 d (doubled t.1 α β) s * v s) =
      ∑ i, fee u d (move α β t) i * v (inl (α i)) := by
  rw [Fintype.sum_sum_type,← Equiv.sum_comp α
    (fun i => tag u t.2 d (doubled t.1 α β) (inl i) * v (inl i))]
  simp only [tag_move u d t α β]
  simp [tag]

omit [DecidableEq ι] in
lemma Pay.pairs_move (h : Pay u) (d : Way) (t : State ι) (α β : Perm ι) :
    gram (doubled t.1 α β) (tag u t.2 d (doubled t.1 α β)) (tag u t.2 d (doubled t.1 α β)) ≤
      pairs u d (move α β t) := by
  simp only [gram,pairs,sum_left u d t α β]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hit_move t α β i k)
      (h.fee_nn _ _ _)) (h.fee_nn _ _ _)

end Bulk.Route.Braid

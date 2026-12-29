module

public import Bulk.MosaicTickets
public import Bulk.RouteAverage
public import Bulk.RouteBound

/-! # A paid transition reads its two physical endpoints from the doubled permutation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route.Braid
open Bulk.Block Bulk.Wire Classical Sum Bulk.Net Bulk.Net.Mosaic
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}
    {X : ι → Point} {c : ι → Paint} {d : Way} {u : ι → ι → ℝ} {K B ε : ℝ}


def fee (u : ι → ι → ℝ) (d : Way) (t : State ι) (i : ι) : ℝ :=
  if t.2 i = some d then u i (t.1 i) else 0

def entry (u : ι → ι → ℝ) : (ι ⊕ ι) → (ι ⊕ ι) → ℝ
  | inr a, inr b => u a b
  | _, _ => 0

def tag (u : ι → ι → ℝ) (c : ι → Paint) (d : Way) (τ : Perm (ι ⊕ ι)) : ι ⊕ ι → ℝ
  | inl i => if c i = some d then entry u (τ.symm (inl i)) (τ (inl i)) else 0
  | inr _ => 0

structure Pay (u : ι → ι → ℝ) : Prop where
  nn : ∀ i t, 0 ≤ u i t
  le : ∀ i t, u i t ≤ 1

omit [Fintype ι] [DecidableEq ι] in
lemma Pay.fee_nn (h : Pay u) (d : Way) (t : State ι) (i : ι) : 0 ≤ fee u d t i := by
  unfold fee
  split
  · exact h.nn _ _
  · exact le_rfl

omit [Fintype ι] [DecidableEq ι] in
lemma Pay.tag_mem (h : Pay u) (c : ι → Paint) (d : Way) (τ : Perm (ι ⊕ ι)) (s : ι ⊕ ι) :
    0 ≤ tag u c d τ s ∧ tag u c d τ s ≤ 1 := by
  cases s with
  | inr => simp [tag]
  | inl i =>
    by_cases he : c i = some d
    · simp only [tag,ite_eq_left he]
      cases τ.symm (inl i) <;> cases τ (inl i) <;> simp [entry,h.nn,h.le]
    · simp [tag,he]

omit [Fintype ι] [DecidableEq ι] in
lemma tag_move (u : ι → ι → ℝ) (d : Way) (t : State ι) (α β : Perm ι) (i : ι) :
    tag u t.2 d (doubled t.1 α β) (inl (α i)) = fee u d (move α β t) i := by
  have he : (doubled t.1 α β).symm (inl (α i)) = inr i :=
    (doubled t.1 α β).symm_apply_apply (inr i)
  rw [tag,he,doubled_left]
  rfl

omit [Fintype ι] in
lemma entry_swap (u : ι → ι → ℝ) (a b : ι) (s t : ι ⊕ ι) :
    entry u s (swap (inl a) (inl b) t) = entry u s t := by
  cases s <;> cases t <;> simp [swap_apply_def,entry]
  split_ifs <;> rfl

omit [Fintype ι] in
lemma tag_fixed (u : ι → ι → ℝ) (c : ι → Paint) (d : Way) (i a b : ι)
    (ha : (inl i : ι ⊕ ι) ≠ inl a) (hb : (inl i : ι ⊕ ι) ≠ inl b) (τ : Perm (ι ⊕ ι)) :
    tag u c d (swap (inl a) (inl b) * τ) (inl i) = tag u c d τ (inl i) := by
  have he : (swap (inl a) (inl b) * τ).symm (inl i) = τ.symm (inl i) := by
    change (swap (inl a) (inl b) * τ : Perm (ι ⊕ ι))⁻¹ (inl i) = _
    rw [mul_inv_rev,swap_inv,Perm.mul_apply,swap_apply_of_ne_of_ne ha hb]
    rfl
  simp only [tag,he,Perm.mul_apply,entry_swap]

end Bulk.Route.Braid

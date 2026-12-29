module

public import Bulk.BlockMean

/-! # Coordinate lines and the intact part of a punctured cube -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



open scoped BigOperators

abbrev Tri (α : Type*) := α × α × α
abbrev Cell (b : ℕ) := Tri (Fin b)
abbrev Point := Tri ℕ

inductive Axis where | x | y | z
  deriving DecidableEq

instance : Fintype Axis where
  elems := {.x,.y,.z}
  complete d := by cases d <;> simp

def atLine {α : Type*} (d : Axis) (r t u : α) : Tri α :=
  match d with
  | .x => (r,t,u)
  | .y => (u,r,t)
  | .z => (t,u,r)

variable {b : ℕ} {α : Type*}

lemma atLine_inj {r t u r' t' u' : α} (d : Axis) :
    atLine d r t u = atLine d r' t' u' ↔ r = r' ∧ t = t' ∧ u = u' := by
  cases d <;> simp [atLine] <;> tauto

lemma line_sum (d : Axis) (D : Cell b → ℝ) :
    (∑ t, ∑ u, ∑ r, D (atLine d r t u)) = ∑ i, D i := by
  simp only [Fintype.sum_prod_type]
  cases d with
  | x =>
    symm
    simp only [atLine]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  | y =>
    simp only [atLine]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  | z => rfl

lemma line_le {D : Cell b → ℝ} (h : ∀ i, 0 ≤ D i) (d : Axis) (t u : Fin b) :
    ∑ r, D (atLine d r t u) ≤ ∑ i, D i := by
  rw [← line_sum d]
  refine le_trans ?_ (Finset.single_le_sum (f := fun t => ∑ u, ∑ r, D (atLine d r t u))
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h _) (Finset.mem_univ t))
  exact Finset.single_le_sum (f := fun u => ∑ r, D (atLine d r t u))
    (fun _ _ => Finset.sum_nonneg fun _ _ => h _) (Finset.mem_univ u)

def Blocked (A : Finset (Cell b)) :=
  Aᶜ.image Prod.fst ∪ Aᶜ.image (fun i => i.2.1) ∪ Aᶜ.image (fun i => i.2.2)

def free (A : Finset (Cell b)) := (Blocked A)ᶜ

def Solid (A : Finset (Cell b)) := Aᶜ.card ≤ 2

variable {A C : Finset (Cell b)}

lemma Solid.size (ha : Solid A) : (Blocked A).card ≤ 6 := by
  unfold Blocked
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le).trans ?_
  unfold Solid at ha
  exact (Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    le_rfl).trans (by omega)

lemma Solid.free_card (ha : Solid A) : b ≤ (free A).card + 6 := by
  have h := Finset.card_add_card_compl (Blocked A)
  rw [Fintype.card_fin] at h
  unfold free
  have hm := ha.size
  omega

lemma Solid.joint (ha : Solid A) (hc : Solid C) :
    b ≤ (free A ∩ free C).card + 12 := by
  have h := Finset.card_inter_add_card_union (free A) (free C)
  have h' := Finset.card_le_univ (free A ∪ free C)
  rw [Fintype.card_fin] at h'
  have := ha.free_card
  have := hc.free_card
  omega

lemma free_line {r t u : Fin b} (d : Axis) (h : r ∈ free A ∨ t ∈ free A ∨ u ∈ free A) :
    atLine d r t u ∈ A := by
  by_contra hh
  have h0 := Finset.mem_compl.mpr hh
  have hz {i : Cell b} (hi : i ∈ Aᶜ) :
      i.1 ∈ Blocked A ∧ i.2.1 ∈ Blocked A ∧ i.2.2 ∈ Blocked A :=
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)),
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)⟩
  have he := hz h0
  cases d <;> simp only [atLine,free,Finset.mem_compl] at he h <;> tauto

def center (A : Finset (Cell b)) (f : Cell b → ℝ) :=
  𝔼 i ∈ free A, 𝔼 j ∈ free A, 𝔼 k ∈ free A, f (i,j,k)

def Regular (A : Finset (Cell b)) (f D : Cell b → ℝ) : Prop :=
  ∀ (d : Axis) (r s t u : Fin b), r.val + 1 = s.val →
    atLine d r t u ∈ A → atLine d s t u ∈ A →
    (f (atLine d r t u) - f (atLine d s t u))^2 ≤ D (atLine d r t u) + D (atLine d s t u)

end Bulk.Block

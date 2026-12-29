module

public import Bulk.BlockWindow

/-! # The two-child pruning rule with an arbitrary first mask -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



open Classical

def Thin (b : ℕ) (M : Mask) :=
  ∀ j x, M (j+1) x → ((Node b x).filter (fun y => ¬M j y)).card ≤ 1

def prune (b : ℕ) (M : Mask) (F : Point → Prop) : Mask
  | 0, x => M 0 x ∧ ¬ F x
  | j+1, x => M (j+1) x ∧
      ((Node b x).filter fun y => M j y ∧ ¬prune b M F j y).card ≤ 1

def allSites : Mask := fun _ _ => True

variable {b j : ℕ} {M : Mask} {x : Point} {F H : Point → Prop}

lemma thin_all (b : ℕ) : Thin b allSites := by simp [Thin,allSites]

@[simp] lemma prune_zero (b : ℕ) (M : Mask) (F : Point → Prop) (x : Point) :
    prune b M F 0 x ↔ M 0 x ∧ ¬ F x := Iff.rfl

lemma prune_succ (b : ℕ) (M : Mask) (F : Point → Prop) (j : ℕ) (x : Point) :
    prune b M F (j+1) x ↔ M (j+1) x ∧
      ((Node b x).filter fun y => M j y ∧ ¬prune b M F j y).card ≤ 1 := Iff.rfl

lemma prune_sub (b : ℕ) (M : Mask) (F : Point → Prop) (j : ℕ) (x : Point) :
    prune b M F j x → M j x := by cases j <;> exact fun h => h.1

lemma prune_mono (h : ∀ y, H y → F y) (b : ℕ) (M : Mask) (j : ℕ) (x : Point) :
    prune b M F j x → prune b M H j x := by
  induction j generalizing x with
  | zero => exact fun hx => ⟨hx.1,mt (h x) hx.2⟩
  | succ j ih =>
    intro hx
    refine ⟨hx.1,le_trans (Finset.card_le_card ?_) hx.2⟩
    intro i hi
    obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨h1,h2,mt (ih _) h3⟩

lemma first_thin (b : ℕ) (F : Point → Prop) : Thin b (prune b allSites F) := by
  intro j x hx
  simpa [allSites] using (prune_succ b allSites F j x).mp hx |>.2

lemma holes_card (b : ℕ) (M : Mask) (j : ℕ) (x : Point) :
    (row b M j x)ᶜ.card = ((Node b x).filter (fun y => ¬M j y)).card := by
  have he : ((Node b x).filter (fun y => ¬M j y)) =
      ((row b M j x)ᶜ).image (child x) := by
    ext i
    simp only [Node,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,
      Finset.mem_compl,mem_row]
    grind
  rw [he,Finset.card_image_of_injective _ (child_inj x)]

lemma Thin.thick (h : Thin b M) : Thick b M := by
  intro j x hx
  rw [Solid,holes_card]
  exact (h _ _ hx).trans (by decide)

lemma Thin.pruned (h : Thin b M) (F : Point → Prop) : Thick b (prune b M F) := by
  intro j x hx
  rw [Solid,holes_card]
  have he : ((Node b x).filter fun y => ¬prune b M F j y) ⊆
      ((Node b x).filter fun y => ¬M j y) ∪
      ((Node b x).filter fun y => M j y ∧ ¬prune b M F j y) := by
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_union] at *
    tauto
  exact (Finset.card_le_card he).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (h _ _ hx.1) hx.2))

lemma Thick.many (h : Thick b M) (hx : M (j+1) x) :
    b^3 ≤ ((Node b x).filter (fun y => M j y)).card + 2 := by
  have hn := h _ _ hx
  rw [Solid,holes_card] at hn
  have he := Finset.card_filter_add_card_filter_not (s := Node b x) (M j)
  rw [node_card] at he
  exact he.symm.le.trans (Nat.add_le_add le_rfl hn)

end Bulk.Block

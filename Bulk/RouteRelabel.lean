module

public import Bulk.RoutePaint

/-! # Relabelling leaves both endpoint classes unchanged -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


variable {X : ι → Point} {π α β : Perm ι} {c : ι → Paint} {i : ι} {d : Way}

omit [Fintype ι] [DecidableEq ι] in
lemma same_off (h : Keeps (send X c) α) (i : ι) : c (α i) = none ↔ c i = none := by
  constructor
  · intro hh
    have he := h i
    rw [send,hh,send] at he
    cases hi : c i <;> simp_all
  · intro hh; rwa [left_off h hh]

omit [Fintype ι] [DecidableEq ι] in
lemma send_eq (h : Keeps (send X c) α) : send X (c ∘ α) = send X c := by
  ext i
  cases hi : c i with
  | none => simp [send,hi,left_off h hi]
  | some d =>
    have hh : c (α i) ≠ none := by simp [same_off h,hi]
    obtain ⟨d',hd⟩ := Option.ne_none_iff_exists'.mp hh
    simp [send,hi,hd]

omit [Fintype ι] [DecidableEq ι] in
lemma land_shift (h : Keeps (send X c) α) (i : ι) :
    land X (c ∘ α) i = land X c (α i) := by
  cases hi : c i with
  | none => simp [land,hi,left_off h hi]
  | some d =>
    have hh : c (α i) ≠ none := by simp [same_off h,hi]
    obtain ⟨d',hd⟩ := Option.ne_none_iff_exists'.mp hh
    simp [land,hd,same_start h]

omit [Fintype ι] [DecidableEq ι] in
lemma receive_eq (h : Keeps (send X c) α) (g : Keeps (receive X π c) β) :
    receive X (β * π * α) (c ∘ α) = receive X π c := by
  funext i
  have he := g.inv i
  simp only [receive,mul_inv_rev,Perm.mul_apply,land_shift h,Perm.inv_def,Equiv.apply_symm_apply]
  exact he

omit [Fintype ι] [DecidableEq ι] in
lemma both_off (h : Keeps (send X c) α) (g : Keeps (receive X π c) β)
    (hi : c i = none) : (β * π * α) i = π i := by
  simp only [Perm.mul_apply,left_off h hi,right_off g hi]

def bunch (X : ι → Point) (c : ι → Paint) (z : Point) (d : Way) :=
  Finset.univ.filter fun i => X i = z ∧ c i = some d

omit [DecidableEq ι] in
lemma bunch_size (h : Keeps (send X c) α) (z : Point) (d : Way) :
    (bunch X (c ∘ α) z d).card = (bunch X c z d).card := by
  exact Finset.card_equiv α (fun i => by simp [bunch,same_start h])

end Bulk.Route

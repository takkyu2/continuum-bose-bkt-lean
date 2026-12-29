module

public import Bulk.RouteShuffle

/-! # Four possible destinations and an unmarked option -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


abbrev Way := Option Axis
abbrev Paint := Option Way

@[simp] lemma ways : Fintype.card Way = 4 := by
  rw [Fintype.card_option]
  change (@Finset.card Axis {Axis.x,Axis.y,Axis.z}) + 1 = 4
  decide

def target (x : Point) : Way → Point
  | none => x
  | some d => x + step d

def send (X : ι → Point) (c : ι → Paint) (i : ι) : Point ⊕ ι :=
  match c i with
  | none => inr i
  | some _ => inl (X i)

def land (X : ι → Point) (c : ι → Paint) (i : ι) : Point ⊕ ι :=
  match c i with
  | none => inr i
  | some d => inl (target (X i) d)

def receive (X : ι → Point) (π : Perm ι) (c : ι → Paint) (i : ι) :=
  land X c (π⁻¹ i)

variable {X : ι → Point} {π α β : Perm ι} {c : ι → Paint} {i : ι} {d : Way}

omit [Fintype ι] [DecidableEq ι] in
lemma send_on (h : c i = some d) (X : ι → Point) : send X c i = inl (X i) := by
  simp [send,h]

omit [Fintype ι] [DecidableEq ι] in
lemma land_on (h : c i = some d) (X : ι → Point) : land X c i = inl (target (X i) d) := by
  simp [land,h]

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma receive_apply (X : ι → Point) (π : Perm ι) (c : ι → Paint) (i : ι) :
    receive X π c (π i) = land X c i := by simp [receive]

omit [Fintype ι] [DecidableEq ι] in
lemma left_off (h : Keeps (send X c) α) (hi : c i = none) : α i = i := by
  have := h i
  unfold send at this
  split at this <;> simp_all

omit [Fintype ι] [DecidableEq ι] in
lemma right_off (h : Keeps (receive X π c) β) (hi : c i = none) : β (π i) = π i := by
  have hh := h (π i)
  rw [receive_apply,receive] at hh
  simp only [land,hi] at hh
  split at hh
  · apply π.symm.injective
    rw [Equiv.symm_apply_apply]
    exact Sum.inr.inj hh
  · contradiction

omit [Fintype ι] [DecidableEq ι] in
lemma same_start (h : Keeps (send X c) α) (i : ι) : X (α i) = X i := by
  cases hi : c i with
  | none => rw [left_off h hi]
  | some d =>
    have hh := h i
    rw [send_on hi,send] at hh
    split at hh <;> simp_all

end Bulk.Route

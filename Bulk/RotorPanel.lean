module

public import Bulk.RotorRound
public import Bulk.RotorCosets

/-! # Coding several invariant tests into one finite-valued scalar cost -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift
variable {X : Type} {z : Space} {S : Finset Wind} {n : ℕ} {H : ℝ}

structure Panel (X : Type) (z : Space) (S : Finset Wind) (n : ℕ) (H : ℝ) where
  tag : Tags z (S → ℕ)
  home : X → ℝ
  field : X → ℝ → ℝ
  live : X → Prop
  nn : ∀ x t, 0 ≤ field x t
  cap : ∀ x t, field x t ≤ H
  pos : 0 ≤ H

namespace Panel

variable (P : Panel X z S n H)

def index (x : X) (w : S) := digits n (P.field x (P.home x + code z w))

def spot (x : X) (w : Wind) := P.tag.val (P.index x) + code z w

def active (t : ℝ) := ∃ q : X × S, P.live q.1 ∧ P.spot q.1 q.2 = t

def cost (t : ℝ) : ℝ :=
  if h : P.active t then readout n (P.index h.choose.1 h.choose.2)
  else if t = 0 then 0 else H+2

lemma record (hz : Function.Injective (code z)) {x : X} (hx : P.live x) (w : S) :
    P.cost (P.spot x w) = approx n (P.field x (P.home x + code z w)) := by
  have h : P.active (P.spot x w) := ⟨(x,w),hx,rfl⟩
  rw [cost,dite_eq_left h]
  obtain ⟨h₁,h₂⟩ := P.tag.inj hz h.choose_spec.2
  rw [h₁,show h.choose.2 = w from Subtype.ext h₂]
  rfl

lemma zero : P.cost 0 = 0 := by
  have h : ¬P.active 0 := fun ⟨⟨x,w⟩,_,he⟩ => P.tag.off _ _ he
  rw [cost,dite_eq_right h,ite_eq_left rfl]

lemma active_set : {t | P.active t}.Countable := by
  refine (Set.countable_range (fun q : (S → ℕ) × S => P.tag.val q.1 + code z q.2)).mono ?_
  rintro _ ⟨⟨x,w⟩,_,rfl⟩
  exact ⟨(P.index x,w),rfl⟩

lemma finite_cost : (Set.range P.cost).Finite := by
  refine (((approx_finite n H).insert 0).insert (H+2)).subset ?_
  rintro _ ⟨t,rfl⟩
  rw [cost]
  split
  next h =>
    refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ?_)
    exact ⟨_,P.cap h.choose.1 (P.home h.choose.1 + code z h.choose.2),rfl⟩
  split <;> simp

end Panel

end Bulk.Roll

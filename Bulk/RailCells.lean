module

public import Bulk.RailBudget

/-! # Testing the supply of both endpoints at each site of the torus -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rail
open Wire Classical Finset Bulk.Cubic Choice
open Route (Way Paint)
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k M : ℕ} [NeZero k]
    {m : Mask k} {π σ τ : Perm ι} {c : ι → Paint} {a b : ι → Bool}
    {u v : Coins k M} {i j : ι} {r p : ℝ}
variable {D : Board ι k} {z : Space} {A : Reading D z}
    {κ : Kept m M ↪ ι} {w : ι → Way → Bool → ℝ}


def index (x : Vertex k) : Block.Point := (x.1.val,x.2.1.val,x.2.2.val)

lemma index_inj : Function.Injective (index (k:=k)) := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ he
  simp only [index,Prod.mk.injEq] at he
  exact Prod.ext (ZMod.val_injective k he.1)
    (Prod.ext (ZMod.val_injective k he.2.1) (ZMod.val_injective k he.2.2))

def location (D : Board ι k) (π : Perm ι) (i : ι) :=
  if Capable D i (π i) then index (D.home i) else (k,0,0)

omit [Fintype ι] [DecidableEq ι] in
lemma location_eq (x : Vertex k) :
    location D π i = index x ↔ D.home i = x ∧ Capable D i (π i) := by
  unfold location
  split
  · rename_i h
    simp [h,index_inj.eq_iff]
  · rename_i h
    simp [h,index,(ZMod.val_lt x.1).ne']

def flag (D : Board ι k) (π : Perm ι) (M : ℕ) (c : ι → Paint) : Mask k :=
  fun e => decide (Route.short M (location D π) c (index e.1))

omit [DecidableEq ι] in
lemma disabled (D : Board ι k) (π : Perm ι) (M : ℕ) (c : ι → Paint) (e : Edge k) :
    flag D π M c e = true ↔ Route.short M (location D π) c (index e.1) := by
  simp [flag]

def Supply (D : Board ι k) (π : Perm ι) (l : ℕ) (x : Vertex k) :=
  ∃ I : Finset ι, I.card = l ∧ ∀ i ∈ I, D.home i = x ∧ Capable D i (π i)

omit [DecidableEq ι] in
lemma Bounded.ready (h : Bounded D r) {l : ℕ} {x : Vertex k} (hs : Supply D π l x) :
    Route.Ready (location D π) (palette D r π) r l (index x) := by
  obtain ⟨I,hc,hh⟩ := hs
  refine ⟨I,?_,hc,fun i hi d => h.full (hh i hi).2 d⟩
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,(location_eq x).mpr (hh i hi)⟩

end Bulk.Rail

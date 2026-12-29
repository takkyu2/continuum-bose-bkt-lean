module

public import Bulk.DeckPlot

/-! # A common indexing of initial and terminal lists -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Deck
open Finset Wire Sail Classical
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t j : ℕ}
    {π τ : Perm ι} {i l : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}
variable {e : Map (Fin n) k r} {ρ : Perm (Fin n)} {a' : Fin k ↪ Fin (k+1)} {z' : Fin (k+1)}
    {hn : n = r*(k+1)+m}

abbrev Rows (k r m : ℕ) := (Fin r × Fin k) ⊕ (Fin r ⊕ Fin m)
abbrev Frame (k r m : ℕ) := (Fin r × Fin (k+1)) ⊕ Fin m

def send (a : Fin k ↪ Fin (k+1)) (z : Fin (k+1)) : Rows k r m → Frame k r m
  | .inl (i,t) => .inl (i,a t)
  | .inr (.inl i) => .inl (i,z)
  | .inr (.inr j) => .inr j

lemma send_inj (h : ∀ i, a' i ≠ z') :
    Function.Injective (send (r:=r) (m:=m) a' z') := by
  rintro (⟨i,t⟩|i|i) (⟨l,u⟩|l|l) <;> simp [send,h,fun i => Ne.symm (h i)]

def separate (h : ∀ i, a' i ≠ z') : Rows k r m ≃ Frame k r m :=
  Equiv.ofBijective (send a' z') ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨send_inj h,by simp [Rows,Frame,mul_add,add_assoc]⟩)

def fromZero (k : ℕ) : Rows k r m ≃ Frame k r m :=
  separate (a':=⟨Fin.castSucc,Fin.castSucc_injective k⟩) (z':=Fin.last k)
    (fun i => Fin.castSucc_ne_last i)

def toLast (k : ℕ) : Rows k r m ≃ Frame k r m :=
  separate (a':=⟨Fin.succ,Fin.succ_injective k⟩) (z':=0) (fun i => Fin.succ_ne_zero i)

@[simp] lemma fromZero_left (i : Fin r) (t : Fin k) :
    fromZero (m:=m) k (.inl (i,t)) = .inl (i,t.castSucc) := rfl

@[simp] lemma toLast_left (i : Fin r) (t : Fin k) :
    toLast (m:=m) k (.inl (i,t)) = .inl (i,t.succ) := rfl

@[simp] lemma fromZero_head (i : Fin r) :
    fromZero (m:=m) k (.inr (.inl i)) = .inl (i,Fin.last k) := rfl

@[simp] lemma toLast_head (i : Fin r) :
    toLast (m:=m) k (.inr (.inl i)) = .inl (i,0) := rfl

@[simp] lemma fromZero_rest (i : Fin m) :
    fromZero (r:=r) k (.inr (.inr i)) = .inr i := rfl

@[simp] lemma toLast_rest (i : Fin m) :
    toLast (r:=r) k (.inr (.inr i)) = .inr i := rfl

end Bulk.Deck

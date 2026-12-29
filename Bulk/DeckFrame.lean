module

public import Bulk.DeckSlice

/-! # Coordinates for the forced legs and the unforced permutation -/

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

def complete {D : Type} [Fintype D] (f : D ↪ Fin n) (h : n = Fintype.card D + m) :
    D ⊕ Fin m ≃ Fin n :=
  let e' : Fin m ≃ ↥((Set.range f)ᶜ : Set (Fin n)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_compl_set,
      Fintype.card_range,Fintype.card_fin,h,Nat.add_sub_cancel_left])
  (Equiv.sumCongr f.toEquivRange e').trans (Equiv.Set.sumCompl (Set.range f))

def finish (e : Map (Fin n) k r) (hn : n = r*(k+1)+m) : Frame k r m ≃ Fin n :=
  complete e (by simpa using hn)

@[simp] lemma finish_map (z : Fin r × Fin (k+1)) :
    finish e hn (.inl z) = e z := rfl

abbrev Front (k r : ℕ) := Fin r × Fin k
abbrev Back (r m : ℕ) := Fin r ⊕ Fin m

def source (e : Map (Fin n) k r) (hn : n = r*(k+1)+m) : Rows k r m ≃ Fin n :=
  (fromZero k).trans (finish e hn)

def sink (e : Map (Fin n) k r) (hn : n = r*(k+1)+m) : Rows k r m ≃ Fin n :=
  (toLast k).trans (finish e hn)

lemma equation (h : Follows e ρ) (hn : n = r*(k+1)+m) (z : Front k r) :
    ρ (source e hn (.inl z)) = sink e hn (.inl z) := h z.1 z.2

def induced (e : Map (Fin n) k r) (hn : n = r*(k+1)+m) (ρ : Perm (Fin n)) :
    Perm (Rows k r m) :=
  ((source e hn).trans ρ).trans (sink e hn).symm

lemma next_inj (e : Map (Fin n) k r) (hn : n = r*(k+1)+m) :
    Function.Injective (induced e hn) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  obtain ⟨x,rfl⟩ := (source e hn).surjective i
  exact (sink e hn).symm.injective (Equiv.congr_fun h x)

lemma next_free (h : Follows e ρ) (hn : n = r*(k+1)+m) (z : Front k r) :
    induced e hn ρ (.inl z) = .inl z := by
  simp only [induced,Equiv.trans_apply,equation h,Equiv.symm_apply_apply]

end Bulk.Deck

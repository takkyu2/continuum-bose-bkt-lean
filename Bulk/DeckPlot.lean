module

public import Bulk.SailTail

/-! # Prescribing disjoint strings of consecutive labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Deck
open Finset Wire Sail Classical
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t j : ℕ}
    {π τ : Perm ι} {i l : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}

abbrev Map (ι : Type) (k r : ℕ) := (Fin r × Fin (k+1)) ↪ ι

def first (e : Map ι k r) : Fin r ↪ ι :=
  ⟨fun i => e (i,0),fun _ _ h => (Prod.mk.inj (e.injective h)).1⟩

def last (e : Map ι k r) : Fin r ↪ ι :=
  ⟨fun i => e (i,Fin.last k),fun _ _ h => (Prod.mk.inj (e.injective h)).1⟩

def Follows (e : Map ι k r) (π : Perm ι) : Prop :=
  ∀ i : Fin r, ∀ j : Fin k, π (e (i,j.castSucc)) = e (i,j.succ)

lemma follows_path {e : Map ι k r} (h : Follows e π) (i : Fin r) (j : Fin (k+1)) :
    e (i,j) = path π (first e i) j.val := by
  induction j using Fin.induction with
  | zero => simp <;> rfl
  | succ j ih => rw [Fin.val_succ,step,← h i j,ih];rfl

lemma last_path {e : Map ι k r} (h : Follows e π) (i : Fin r) :
    last e i = path π (first e i) k := follows_path h i (Fin.last k)

def lay (f : Fin r ↪ ι) (h : ∀ i, Start π k U (f i)) : Map ι k r :=
  ⟨fun z => path π (f z.1) z.2.val,by
    rintro ⟨i,j⟩ ⟨l,t⟩ he
    obtain ⟨ha,hb⟩ := distinct (h i) (h l) (Nat.le_of_lt_succ j.isLt)
      (Nat.le_of_lt_succ t.isLt) he
    exact Prod.ext (f.injective ha) (Fin.ext hb)⟩

lemma lay_first (f : Fin r ↪ ι) (h : ∀ i, Start π k U (f i)) (i : Fin r) :
    first (lay f h) i = f i := Sail.zero π (f i)

lemma lay_follows (f : Fin r ↪ ι) (h : ∀ i, Start π k U (f i)) : Follows (lay f h) π := by
  exact fun i j => (step π (f i) j.val).symm

def counted (π : Perm ι) (k : ℕ) (A : ι → ι → Prop) (U : Finset ι) :=
  (starts π k U).filter (fun i => A i (path π i k))

def Valid (π : Perm ι) (A : ι → ι → Prop) (e : Map ι k r) :=
  Follows e π ∧ ∀ i, A (first e i) (last e i)

end Bulk.Deck

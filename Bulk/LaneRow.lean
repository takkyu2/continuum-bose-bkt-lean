module

public import Bulk.LaneSite

/-! # A fiber specifies the permutation off a set of starting labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lane
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
variable {Z : Finset Point} {O : Point → Space} {X Y : Fin n → Space} {S : Finset G}


def Agree (G : Finset (Fin n)) (σ π : Perm (Fin n)) := ∀ i ∉ G, σ i = π i

def first (G : Finset (Fin n)) (X : Fin n → Space) (i : G) := X i

def last (G : Finset (Fin n)) (Y : Fin n → Space) (π : Perm (Fin n)) (i : G) := Y (π i)

def Legal (L h r s H : ℝ) (k : ℕ) (E : Paths m j) (G : Finset (Fin n))
    (X Y : Fin n → Space) (σ π : Perm (Fin n)) :=
  Agree G σ π ∧ ∀ i : G, Link L h r s H (k+1) E (X i) (Y (π i))

def right (G : Finset (Fin n)) (S : Finset G) (i : Fin n) := ∃ u : G, u.val = i ∧ u ∉ S

def back (F : Fit ha v C R L h r s A H) (q : ℝ) (l : ℕ) (E : Paths m j)
    (G : Finset (Fin n)) (S : Finset G) (X Y : Fin n → Space) (σ π : Perm (Fin n)) :=
  let P := first G X
  let Q := mask P (last G Y π) S
  if Agree G σ π then
    (capMass h a)^G.card * remainder ha F.meas L F.step r l E P Q (graph L r Q) q S else 0

lemma unchanged (F : Fit ha v C R L h r s A H) (q : ℝ) (l : ℕ) (E : Paths m j)
    (X Y : Fin n → Space) (σ : Perm (Fin n))
    (he : ∀ i, ¬right G S i → π i = τ i) :
    back F q l E G S X Y σ π = back F q l E G S X Y σ τ := by
  have hg : Agree G σ π ↔ Agree G σ τ := by
    have hh (i : Fin n) (hi : i ∉ G) : ¬right G S i := by
      rintro ⟨w,rfl,_⟩
      exact hi w.property
    exact forall_congr' fun i => forall_congr' fun hi => by rw [he i (hh i hi)]
  have hm : mask (first G X) (last G Y π) S = mask (first G X) (last G Y τ) S := by
    funext i
    unfold mask last
    split
    · rename_i hi
      rw [he i.val (by
        rintro ⟨w,hw,hw'⟩
        exact hw' ((Subtype.ext hw : w = i).symm ▸ hi))]
    rfl
  simp only [back,hm,hg]

end Bulk.Lane

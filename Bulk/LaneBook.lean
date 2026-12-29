module

public import Bulk.LaneCharge

/-! # Summable exceptional rows in each physical matching -/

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


def mass (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r s H : ℝ) (l : ℕ)
    (E : Paths m j) (G : Finset (Fin n)) (X Y : Fin n → Space) (σ π : Perm (Fin n)) :=
  if Legal L h r s H k E G X Y σ π then
    gross ha v L h r l E (first G X) (last G Y π) else 0

def Valid (L h r s H b D : ℝ) (k : ℕ) (E : Paths m j) (G : Finset (Fin n))
    (X Y : Fin n → Space) (σ : Perm (Fin n)) :=
  ∀ π, Legal L h r s H k E G X Y σ π →
    Family L h r s H b D (k+1) E (first G X) (last G Y π) (graph L r (last G Y π))

lemma book (F : Loose ha v C R L h r s A H b q D) (l : ℕ)
    (hv : Valid L h r s H b D k E G X Y σ) (π : Perm (Fin n)) :
    let w := fun S : Finset G => piece F.toFit q l E G S X Y σ π
    let u := mass ha v L h r s H l E G X Y σ π
    (∑ S, w S) = u ∧ ∀ I : Finset G, ∑ S : Finset G with I ⊆ S, w S ≤
      (ENNReal.ofReal (3*q))^I.card * u := by
  by_cases he : Legal L h r s H k E G X Y σ π
  · simp only [piece,mass,ite_eq_left he]
    obtain ⟨he',hu⟩ := F.expand (hv π he) l
    exact ⟨he'.symm,hu⟩
  simp [piece,mass,he]

def fine (c : ℕ) (q : ℝ) := c * ENNReal.ofReal (3*q)

def short (c : ℕ) (P : Point → Finset ι) (z : Point) := (P z).card < c

lemma bill (F : Loose ha v C R L h r s A H b q D) (l c : ℕ)
    (hv : Valid L h r s H b D k E G X Y σ) (π : Perm (Fin n))
    (hs : Sites L B t Z O) {W : Finset Point} (hw : W ⊆ Z) :
    let P := pool L B O G X Y π
    (∑ S : Finset G, if ∀ z ∈ W, Drop c P S z then piece F.toFit q l E G S X Y σ π else 0) ≤
      due (fine c q) (short c P) W * mass ha v L h r s H l E G X Y σ π := by
  have hh := charge (I:=∅) (W:=W) (P:=pool L B O G X Y π) c (book F l hv π).2
    (fun _ hz _ ht => pools hs G X Y π (hw hz) (hw ht)) (by simp)
  simp only [claim,empty_subset,true_and,card_empty,pow_zero,one_mul] at hh
  exact hh

end Bulk.Lane

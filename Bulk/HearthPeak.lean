module

public import Bulk.AnvilMatch

/-! # A second maximal set with a terminal fee test -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Hearth
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
open Gate (start)
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
variable {X Y : Fin n → Space} {Z : Paths (Yard.spare σ k G).card j}
open Yard
variable {V₁ V₂ : Finset Space} {ξ : ℝ} {O : Finset (Fin n)}


def origins (I : Finset (Fin n)) (P : Paths n j) := I.image (Gate.start P)

def terminals (k : ℕ) (I : Finset (Fin n)) (π : Perm (Fin n)) (P : Paths n j) :=
  I.image (stop π P (k+1))

def Low (L h r ε : ℝ) (k : ℕ) (I : Finset (Fin n)) (π : Perm (Fin n))
    (P : Paths n j) (i : Fin n) :=
  Kiln.Safe L h r ε (origins I P) (terminals k I π P)
    (start P i) (stop π P (k+1) i) (strip π k P i)

def Checked (L h r s H b D ε : ℝ) (k : ℕ) (W I : Finset (Fin n))
    (π : Perm (Fin n)) (P : Paths n j) (G : Finset (Fin n)) :=
  Admit L h r s H b D k W π P G ∧ ∀ i ∈ G, Low L h r ε k I π P i

def Both (L h r s H b D ε : ℝ) (k : ℕ) (W I : Finset (Fin n))
    (π : Perm (Fin n)) (P : Paths n j) (G : Finset (Fin n)) :=
  Peak L h r s H b D k W π P I ∧ Checked L h r s H b D ε k W I π P G ∧
    ∀ J, Checked L h r s H b D ε k W I π P J → J ⊆ G

lemma Both.sub (hg : Both L h r s H b D ε k W I π P G) : G ⊆ I :=
  hg.1.2 _ hg.2.1.1

lemma both (L : ℝ) (hh : 0 < h) (r s H b D ε : ℝ) (k : ℕ)
    (W : Finset (Fin n)) (π : Perm (Fin n)) (P : Paths n j)
    (hi : Peak L h r s H b D k W π P I) :
    ∃! G, Both L h r s H b D ε k W I π P G := by
  let A := Checked L h r s H b D ε k W I π P
  let G := univ.filter fun i => ∃ J, A J ∧ i ∈ J
  have hs (J : Finset (Fin n)) (hj : A J) : J ⊆ G :=
    fun i hw => mem_filter.mpr ⟨mem_univ _,J,hj,hw⟩
  have hg : A G := by
    constructor
    · intro i hi
      obtain ⟨J,hJ,hi'⟩ := (mem_filter.mp hi).2
      exact (hJ.1 _ hi').raise hh (hs _ hJ)
    intro i hi
    obtain ⟨J,hJ,hi'⟩ := (mem_filter.mp hi).2
    exact hJ.2 _ hi'
  exact ⟨G,⟨hi,hg,hs⟩,fun _ he => Subset.antisymm (hs _ he.2.1) (he.2.2 G hg)⟩

end Bulk.Hearth

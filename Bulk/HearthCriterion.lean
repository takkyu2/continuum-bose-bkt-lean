module

public import Bulk.HearthMove

/-! # A fixed screen for every reassignment with the same exterior -/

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


lemma criterion (a₁ : View k W G σ X Y Z π P) (a₂ : View k W G σ X Y Z τ Q)
    (hh : 0 < h) (hg : Both L h r s H b D ε k W I π P G) :
    Both L h r s H b D ε k W I τ Q G ↔
      Legal L h r s H k Z G X Y σ τ ∧
      (∀ i : G, Inside L r (X i) (strip τ k Q i)) ∧
        ∀ i : G, Kiln.Safe L h r ε (origins I P) (terminals k I π P)
          (X i) (Y (τ i)) (strip τ k Q i) := by
  have e := a₁.echo a₂
  have e' := grow e hg.sub hg.1.1.sub
  have hr (i : Fin n) (hi : i ∈ G) : Low L h r ε k I τ Q i ↔
      Kiln.Safe L h r ε (origins I P) (terminals k I π P) (X i) (Y (τ i)) (strip τ k Q i) := by
    rw [Low,heads e',tails e',a₂.origin _ hi,a₂.dest _ hi]
  constructor
  · intro hu
    refine ⟨a₂.legal hu.2.1.1,fun i => ?_,fun i => (hr i i.property).mp (hu.2.1.2 _ i.property)⟩
    rw [← a₂.origin _ i.property]
    exact (hu.2.1.1 _ i.property).inside
  rintro ⟨hl,hp,hx⟩
  refine move hg hh e ⟨?_,fun i hi => (hr i hi).mpr (hx ⟨i,hi⟩)⟩
  intro i hi
  have he := hl.2 ⟨i,hi⟩
  refine ⟨e.light (hg.2.1.1 _ hi).light (hg.2.1.1 _ (e.fixes.take hi)).light,?_,?_,?_,?_⟩
  · rw [a₂.origin _ hi];exact hp ⟨i,hi⟩
  · rw [a₂.origin _ hi,a₂.dest _ hi];exact he.near
  · rw [a₂.cost,a₂.origin _ hi];exact he.start
  rw [a₂.cost,a₂.dest _ hi];exact he.stop

end Bulk.Hearth

module

public import Bulk.YardView

/-! # A fixed exterior determines the event up to row and strip constraints -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Yard
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}


lemma View.criterion (a₁ : View k W G σ X Y Z π P) (a₂ : View k W G σ X Y Z τ Q)
    (hh : 0 < h) (hg : Peak L h r s H b D k W π P G) :
    Peak L h r s H b D k W τ Q G ↔
      Legal L h r s H k Z G X Y σ τ ∧
        ∀ i : G, Inside L r (X i) (strip τ k Q i) := by
  constructor
  · intro ha
    refine ⟨a₂.legal ha.1,fun i => ?_⟩
    rw [← a₂.origin _ i.property]
    exact (ha.1 _ i.property).inside
  rintro ⟨hl,hp⟩
  have e := a₁.echo a₂
  apply hg.move hh e
  intro i hi
  have he := hl.2 ⟨i,hi⟩
  refine ⟨e.light (hg.1 _ hi).light (hg.1 _ (e.fixes.take hi)).light,?_,?_,?_,?_⟩
  · rw [a₂.origin _ hi]; exact hp ⟨i,hi⟩
  · rw [a₂.origin _ hi,a₂.dest _ hi];exact he.near
  · rw [a₂.cost,a₂.origin _ hi];exact he.start
  rw [a₂.cost,a₂.dest _ hi];exact he.stop

lemma View.rewire (a₁ : View k W G σ X Y Z π P)
    (he : Agree G σ τ) : View k W G σ X Y Z τ P := by
  have e : Echo k W G π τ P P :=
    ⟨⟨a₁.toAligned.symm.sub,fun i hi => (a₁.agree i hi).symm.trans (he i hi)⟩,
      fun _ _ => rfl,fun _ _ => rfl⟩
  refine ⟨⟨a₁.sub,he⟩,a₁.origin,?_,a₁.outer⟩
  intro i hi
  rw [e.endpt (e.sub hi),a₁.dest _ (e.fixes.take hi)]
  simp [swapRows]

end Bulk.Yard

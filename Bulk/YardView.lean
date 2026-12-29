module

public import Bulk.YardTransfer

/-! # Positions that are held fixed through the integration over strings -/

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


structure View (k : ℕ) (W G : Finset (Fin n)) (σ : Perm (Fin n))
    (X Y : Fin n → Space) (Z : Paths (spare σ k G).card j)
    (π : Perm (Fin n)) (P : Paths n j) : Prop extends Aligned k W G σ π where
  origin : ∀ i ∈ G, start P i = X i
  dest : ∀ i ∈ G, stop π P (k+1) i = Y (π i)
  outer : listOut (spare σ k G) P = Z

lemma View.echo (a₁ : View k W G σ X Y Z π P) (a₂ : View k W G σ X Y Z τ Q) :
    Echo k W G π τ P Q := by
  refine ⟨⟨a₁.toAligned.symm.sub,fun i hi => (a₁.agree i hi).symm.trans (a₂.agree i hi)⟩,
    fun i hi => (a₁.origin i hi).trans (a₂.origin i hi).symm,?_⟩
  rw [a₁.spares]
  intro i hi
  obtain ⟨u,hu⟩ := (Fen.index (spare σ k G)).surjective ⟨i,hi⟩
  have he := congrFun (a₁.outer.trans a₂.outer.symm) u
  simpa only [listOut,hu] using he

lemma View.cost (a₁ : View k W G σ X Y Z π P) (L h r : ℝ) (x : Space) :
    fee L h r k x P (spare π k G) = hazard L h r (k+1) x Z := by
  rw [a₁.spares,fee_list,a₁.outer]

lemma View.legal (a₁ : View k W G σ X Y Z π P)
    (hg : Admit L h r s H b D k W π P G) : Legal L h r s H k Z G X Y σ π := by
  refine ⟨a₁.agree,fun i => ?_⟩
  rw [← a₁.origin _ i.property,← a₁.dest _ i.property]
  have hi := hg _ i.property
  exact ⟨hi.near,by rw [← a₁.cost];exact hi.first,by rw [← a₁.cost];exact hi.last⟩

end Bulk.Yard

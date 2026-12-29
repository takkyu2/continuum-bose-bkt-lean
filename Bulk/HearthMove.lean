module

public import Bulk.HearthEcho

/-! # Preserving both maximal sets when rows are rewired -/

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


lemma carry (h₀ : Peak L h r s H b D k W σ P I) (hh : 0 < h)
    (e : Echo k W G σ π P Q) (hs : G ⊆ I) (hg : Admit L h r s H b D k W π Q G) :
    Peak L h r s H b D k W π Q I := by
  apply h₀.move hh (grow e hs h₀.1.sub)
  intro i hi
  by_cases hw : i ∈ G
  · exact (hg _ hw).raise hh hs
  exact e.remains hs h₀.1 hi hw

lemma move (h₀ : Both L h r s H b D ε k W I σ P G) (hh : 0 < h)
    (e : Echo k W G σ π P Q) (hg : Checked L h r s H b D ε k W I π Q G) :
    Both L h r s H b D ε k W I π Q G := by
  have ho := carry h₀.1 hh e h₀.sub hg.1
  refine ⟨ho,hg,fun J hJ => Subset.trans subset_union_right (h₀.2.2 (G ∪ J) ?_)⟩
  constructor
  · intro i hi
    by_cases hx : i ∈ G
    · exact (h₀.2.1.1 _ hx).raise hh subset_union_left
    exact e.symm.remains subset_union_left (hg.1.union hJ.1 hh) hi hx
  intro i hi
  by_cases hx : i ∈ G
  · exact h₀.2.1.2 _ hx
  have hi' := (mem_union.mp hi).resolve_left hx
  exact (low_move e.symm h₀.sub ho.1.sub (hJ.1.sub hi') hx).mpr (hJ.2 _ hi')

end Bulk.Hearth

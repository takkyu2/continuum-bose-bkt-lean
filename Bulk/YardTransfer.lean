module

public import Bulk.YardAdmit

/-! # The maximal test is unchanged when a chosen block is resampled -/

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


lemma Echo.remains (e : Echo k W G σ π P Q)
    (hs : G ⊆ I) (hI : Admit L h r s H b D k W σ P I) (hi : i ∈ I) (hx : i ∉ G) :
    Pass L h r s H b D k W π Q I i := by
  have he := hI i hi
  have ha := hI.sub hi
  have hu (x : Space) :
      fee L h r k x Q (spare π k I) = fee L h r k x P (spare σ k I) := by
    rw [e.more hs hI.sub]
    exact (fee_eq _ _ _ _ _ fun _ hw => e.back _ (spare_anti hs hw)).symm
  have hz : stop π Q (k+1) i = stop σ P (k+1) i := by rw [e.endpt ha,e.fixes _ hx]
  refine ⟨e.light he.light (by rw [e.fixes i hx];exact he.light),?_,?_,?_,?_⟩
  · rw [e.head ha,e.other ha hx];exact he.inside
  · rw [e.head ha,hz];exact he.near
  · rw [hu,e.head ha];exact he.first
  rw [hu,hz];exact he.last

lemma Admit.union (hg : Admit L h r s H b D k W π P G)
    (hi : Admit L h r s H b D k W π P I) (hh : 0 < h) :
    Admit L h r s H b D k W π P (G ∪ I) := by
  intro i he
  rcases mem_union.mp he with hx|hx
  · exact (hg i hx).raise hh subset_union_left
  exact (hi i hx).raise hh subset_union_right

lemma Peak.move (h₀ : Peak L h r s H b D k W σ P G) (hh : 0 < h)
    (e : Echo k W G σ π P Q) (hg : Admit L h r s H b D k W π Q G) :
    Peak L h r s H b D k W π Q G := by
  refine ⟨hg,fun I hI => Subset.trans subset_union_right (h₀.2 (G ∪ I) ?_)⟩
  intro i hi
  by_cases hx : i ∈ G
  · exact (h₀.1 _ hx).raise hh subset_union_left
  exact e.symm.remains subset_union_left (hg.union hI hh) hi hx

end Bulk.Yard

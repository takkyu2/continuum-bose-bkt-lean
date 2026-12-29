module

public import Bulk.YardValid
public import Bulk.YardMeas

/-! # An enlarged maximal family for an open string with a designated start -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Portal
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}


def Partial (L h r s H b D : ℝ) (k : ℕ) (W : Finset (Fin n)) (π : Perm (Fin n))
    (P : Paths n j) (i : Fin n) (G : Finset (Fin n)) :=
  i ∈ G ∧ G ⊆ starts π (k+1) W ∧ ∀ w ∈ G.erase i, Pass L h r s H b D k W π P G w

def Largest (L h r s H b D : ℝ) (k : ℕ) (W : Finset (Fin n)) (π : Perm (Fin n))
    (P : Paths n j) (i : Fin n) (G : Finset (Fin n)) :=
  Partial L h r s H b D k W π P i G ∧ ∀ I, Partial L h r s H b D k W π P i I → I ⊆ G

lemma unique (ha : Largest L h r s H b D k W π P i G)
    (hb : Largest L h r s H b D k W π P i I) : G = I :=
  Subset.antisymm (hb.2 _ ha.1) (ha.2 _ hb.1)

lemma remains (e : Echo k W G σ π P Q)
    (hs : G ⊆ I) (hI : I ⊆ starts σ (k+1) W)
    (he : Pass L h r s H b D k W σ P I i) (hx : i ∉ G) :
    Pass L h r s H b D k W π Q I i := by
  have ha := he.light.1
  have hu (x : Space) :
      fee L h r k x Q (spare π k I) = fee L h r k x P (spare σ k I) := by
    rw [e.more hs hI]
    exact (fee_eq _ _ _ _ _ fun _ hw => e.back _ (spare_anti hs hw)).symm
  have hz : stop π Q (k+1) i = stop σ P (k+1) i := by rw [e.endpt ha,e.fixes _ hx]
  refine ⟨e.light he.light (by rw [e.fixes i hx];exact he.light),?_,?_,?_,?_⟩
  · rw [e.head ha,e.other ha hx];exact he.inside
  · rw [e.head ha,hz];exact he.near
  · rw [hu,e.head ha];exact he.first
  rw [hu,hz];exact he.last


lemma largest (a₁ : View k W G σ X Y Z π P) (a₂ : View k W G σ X Y Z τ Q)
    (hh : 0 < h) (hg : Peak L h r s H b D k W π P G)
    (hi : i ∈ G) (hl : Legal L h r s H k Z G X (Function.update Y (τ i) z) σ τ)
    (hp : ∀ w : G, Inside L r (X w) (strip τ k Q w)) :
    Largest L h r s H b D k W τ Q i G := by
  have e := a₁.echo a₂
  have hs := a₂.toAligned.symm.sub
  refine ⟨⟨hi,hs,?_⟩,?_⟩
  · intro w hw
    obtain ⟨hn,hw⟩ := mem_erase.mp hw
    have he := hl.2 ⟨w,hw⟩
    change Link L h r s H (k+1) Z (X w) (Function.update Y (τ i) z (τ w)) at he
    rw [Function.update_of_ne (show τ w ≠ τ i from fun h => hn (τ.injective h))] at he
    refine ⟨e.light (hg.1 _ hw).light (hg.1 _ (e.fixes.take hw)).light,?_,?_,?_,?_⟩
    · rw [a₂.origin _ hw];exact hp ⟨w,hw⟩
    · rw [a₂.origin _ hw,a₂.dest _ hw];exact he.near
    · rw [a₂.cost,a₂.origin _ hw];exact he.start
    rw [a₂.cost,a₂.dest _ hw];exact he.stop
  intro I hI
  refine Subset.trans subset_union_right (hg.2 (G ∪ I) ?_)
  intro w hw
  by_cases he : w ∈ G
  · exact (hg.1 w he).raise hh subset_union_left
  have hn : w ≠ i := fun h => he (h.symm ▸ hi)
  have hpw := hI.2.2 w (mem_erase.mpr ⟨hn,(mem_union.mp hw).resolve_left he⟩)
  exact remains e.symm subset_union_left (union_subset hs hI.2.1)
    (hpw.raise hh subset_union_right) he

end Bulk.Portal

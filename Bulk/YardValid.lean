module

public import Bulk.YardCriterion

/-! # Degree and separation at every legal matching -/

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


lemma View.valid (a₁ : View k W G σ X Y Z π P)
    (hg : Admit L h r s H b D k W π P G) :
    Valid L h r s H (b/3) D k Z G X Y σ := by
  intro τ ht
  have a₂ := a₁.rewire ht.1
  have e := a₁.echo a₂
  have hl (i : G) : Road.Light L r b D τ P (k+1) W i :=
    e.light (hg _ i.property).light (hg _ (e.fixes.take i.property)).light
  have hx (i : G) : start P i = first G X i := a₂.origin _ i.property
  have hy (i : G) : stop τ P (k+1) i = last G Y τ i := a₂.dest _ i.property
  refine ⟨ht.2,?_,?_,?_,?_⟩
  · intro i w hi he
    exact lt_of_not_ge fun hu => he ⟨hi,hu⟩
  · intro i w he
    rw [← hx,← hx]
    exact (hl i).2.1 _ (hl w).1 (fun h => he.1 (Subtype.ext h))
  · intro i w he
    rw [← hy,← hy]
    exact (hl i).2.2.1 _ (hl w).1 (fun h => he.1 (Subtype.ext h))
  intro i
  refine le_trans (Nat.cast_le.mpr ?_) (hl i).2.2.2
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro w hw
  have he := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
  exact mem_filter.mpr ⟨(hl w).1,by rw [hy w,hy i];exact he.2⟩

end Bulk.Yard

module

public import Bulk.HearthEnds

/-! # Every legal rewiring has the required endpoint screens -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Hearth
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block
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


lemma inj (hb : 0 < b) (hx : Arcade.Apart L b X G) :
    Function.Injective (first G X) := by
  intro i w h
  by_contra he
  have hh := hx w w.property i i.property (fun e => he (Subtype.ext e.symm))
  change X i = X w at h
  rw [h,sub_self] at hh
  have hz := Choice.torusNorm_le L 0 0
  rw [period_zero,add_zero,norm_zero] at hz
  linarith

lemma valid (F : Fit ha v C R L h r s A H) (hr : r ≤ L) (hb : 0 < b) (hd : 0 ≤ D)
    (a₁ : View k W G σ X Y Z π P) (hg : Admit L h r s H b D k W π P I) (hs : G ⊆ I)
    (hg' : Admit L h r s H b D k W π P G) :
    Anvil.Valid L h r s H (b/3) (capacity D) k Z (origins I P) (terminals k I π P) G X Y σ := by
  intro τ ht
  have a₂ := a₁.rewire ht.1
  have e := grow (a₁.echo a₂) hs hg.sub
  have hm := Arcade.room a₁ hg'
  have hw (i : G) := hs i.property
  refine ⟨⟨inj (by positivity) hm.start,?_,?_⟩,
    ⟨inj (by positivity) (hm.stop _ ht.1),?_,?_⟩,ht.2⟩
  · intro i
    unfold Lane.first
    rw [← a₁.origin _ i.property]
    exact mem_image_of_mem _ (hw i)
  · intro i
    unfold Lane.first
    rw [← a₁.origin _ i.property]
    exact (fences F hr hd hg (hw i)).1
  · intro i
    unfold last
    rw [← a₂.dest _ i.property,e.endpt (hg.sub (hw i))]
    exact mem_image_of_mem _ (e.fixes.take (hw i))
  intro i
  unfold last
  rw [← a₂.dest _ i.property,e.endpt (hg.sub (hw i))]
  exact (fences F hr hd hg (e.fixes.take (hw i))).2

end Bulk.Hearth

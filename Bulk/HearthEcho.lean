module

public import Bulk.HearthPeak

/-! # The two terminal sets are independent of assignments inside any subset -/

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


lemma grow (e : Echo k W G σ π P Q) (hs : G ⊆ I) (hi : I ⊆ starts σ (k+1) W) :
    Echo k W I σ π P Q := by
  refine ⟨⟨hi,fun i h => e.agree i fun hw => h (hs hw)⟩,fun i h => ?_,
    fun i h => e.back i (spare_anti hs h)⟩
  exact (e.head (hi h)).symm

lemma heads (e : Echo k W I σ π P Q) :
    origins I Q = origins I P :=
  image_congr (fun i hi => e.head (e.sub hi))

lemma tails_le (e : Echo k W I σ π P Q) :
    terminals k I π Q ⊆ terminals k I σ P := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨_,e.fixes.take hi,(e.endpt (e.sub hi)).symm⟩

lemma tails (e : Echo k W I σ π P Q) :
    terminals k I π Q = terminals k I σ P :=
  Subset.antisymm (tails_le e) (tails_le e.symm)

lemma low_move (e : Echo k W G σ π P Q) (hs : G ⊆ I) (hi : I ⊆ starts σ (k+1) W)
    (hi' : i ∈ starts σ (k+1) W) (hx : i ∉ G) :
    Low L h r ε k I π Q i ↔ Low L h r ε k I σ P i := by
  have a := grow e hs hi
  rw [Low,Low,heads a,tails a,e.head hi',e.endpt hi',e.fixes i hx,e.other hi' hx]

end Bulk.Hearth

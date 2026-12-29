module

public import Bulk.YardStrong

/-! # A common space of exterior variables for all matchings -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Depot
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
open Estuary Yard Basin
open Cove (Vec)
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim)
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_pi_pi)
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}
    {T₀ : G → Paths (k+1) j} {e : Aligned k W G σ π}


abbrev Front (G : Finset (Fin n)) (k : ℕ) := G × Fin (k+1)

abbrev Rear (σ : Perm (Fin n)) (k : ℕ) (G : Finset (Fin n)) := Fin (spare σ k G).card

def label (σ : Perm (Fin n)) (k : ℕ) (G : Finset (Fin n)) (u : Rear σ k G) :=
  (Fen.index (spare σ k G) u).val

def read (_e : Aligned k W G σ π) : Front G k ⊕ Rear σ k G → Fin n :=
  Sum.elim (fun u => path π u.1 u.2.val) (label σ k G)

lemma sep (e : Aligned k W G σ π) (u : Front G k) (w : Rear σ k G) :
    path π u.1 u.2.val ≠ label σ k G w := by
  have hw : label σ k G w ∈ spare π k G := e.spares.symm ▸ (Fen.index (spare σ k G) w).property
  exact mem_spare.mp hw _ u.1.property _

lemma read_inj (e : Aligned k W G σ π) : Function.Injective (read e) := by
  rintro (u|w) (u'|w') he
  · have hs := e.symm.sub
    obtain ⟨h₁,h₂⟩ := distinct (mem_starts.mp (hs u.1.property))
      (mem_starts.mp (hs u'.1.property)) u.2.isLt.le u'.2.isLt.le he
    exact congrArg Sum.inl (Prod.ext (Subtype.ext h₁) (Fin.ext h₂))
  · exact (sep e u w' he).elim
  · exact (sep e u' w he.symm).elim
  exact congrArg Sum.inr ((Fen.index (spare σ k G)).injective (Subtype.ext he))

lemma read_surj (e : Aligned k W G σ π) : Function.Surjective (read e) := by
  intro i
  by_cases hi : i ∈ spare π k G
  · rw [e.spares] at hi
    obtain ⟨u,hu⟩ := (Fen.index (spare σ k G)).surjective ⟨i,hi⟩
    exact ⟨.inr u,congrArg Subtype.val hu⟩
  rw [mem_spare] at hi
  push Not at hi
  obtain ⟨w,hw,t,ht⟩ := hi
  exact ⟨.inl (⟨w,hw⟩,t),ht⟩

def line (e : Aligned k W G σ π) : Front G k ⊕ Rear σ k G ≃ Fin n :=
  Equiv.ofBijective (read e) ⟨read_inj e,read_surj e⟩

end Bulk.Depot

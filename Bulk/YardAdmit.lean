module

public import Bulk.YardCost

/-! # A largest admissible subset, specified by a monotone test -/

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


structure Pass (L h r s H b D : ℝ) (k : ℕ) (W : Finset (Fin n)) (π : Perm (Fin n))
    (P : Paths n j) (I : Finset (Fin n)) (i : Fin n) : Prop where
  light : Road.Light L r b D π P (k+1) W i
  inside : Inside L r (start P i) (strip π k P i)
  near : torusNorm L (stop π P (k+1) i-start P i) ≤ s*√(((k+1:ℕ):ℝ)*duration h j)
  first : fee L h r k (start P i) P (spare π k I) ≤ H
  last : fee L h r k (stop π P (k+1) i) P (spare π k I) ≤ H

def Admit (L h r s H b D : ℝ) (k : ℕ) (W : Finset (Fin n)) (π : Perm (Fin n))
    (P : Paths n j) (I : Finset (Fin n)) :=
  ∀ i ∈ I, Pass L h r s H b D k W π P I i

def Peak (L h r s H b D : ℝ) (k : ℕ) (W : Finset (Fin n)) (π : Perm (Fin n))
    (P : Paths n j) (G : Finset (Fin n)) :=
  Admit L h r s H b D k W π P G ∧ ∀ I, Admit L h r s H b D k W π P I → I ⊆ G

lemma Pass.raise (he : Pass L h r s H b D k W π P I i) (hh : 0 < h) (hs : I ⊆ J) :
    Pass L h r s H b D k W π P J i :=
  ⟨he.light,he.inside,he.near,(fee_mono hh (spare_anti hs) ..).trans he.first,
    (fee_mono hh (spare_anti hs) ..).trans he.last⟩

lemma Admit.sub (h : Admit L h r s H b D k W π P I) : I ⊆ starts π (k+1) W :=
  fun i hi => (h i hi).light.1

lemma peak (L : ℝ) (hh : 0 < h) (r s H b D : ℝ) (k : ℕ) (W : Finset (Fin n))
    (π : Perm (Fin n)) (P : Paths n j) : ∃! G, Peak L h r s H b D k W π P G := by
  let A := Admit L h r s H b D k W π P
  let G := univ.filter fun i => ∃ I, A I ∧ i ∈ I
  have hs (I : Finset (Fin n)) (hi : A I) : I ⊆ G :=
    fun i hw => mem_filter.mpr ⟨mem_univ _,I,hi,hw⟩
  have hg : A G := by
    intro i hi
    obtain ⟨I,hI,hi'⟩ := (mem_filter.mp hi).2
    exact (hI _ hi').raise hh (hs _ hI)
  exact ⟨G,⟨hg,hs⟩,fun _ he => Subset.antisymm (hs _ he.1) (he.2 G hg)⟩

end Bulk.Yard

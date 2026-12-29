module

public import Bulk.YardSpare

/-! # A permutation change relabels only the positive times of selected strings -/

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


structure Aligned (k : ℕ) (W G : Finset (Fin n)) (σ π : Perm (Fin n)) : Prop where
  sub : G ⊆ starts σ (k+1) W
  agree : Agree G σ π

def swapRows (σ π : Perm (Fin n)) := σ⁻¹ * π

namespace Aligned

variable (e : Aligned k W G σ π)
include e

lemma fixes : Fixed (swapRows σ π) G := by
  intro i hi
  simp [swapRows,← e.agree i hi]

lemma fixes_all : Fixed (swapRows σ π) (starts σ (k+1) W) :=
  fun i hi => e.fixes i (fun hg => hi (e.sub hg))

lemma same : starts π (k+1) W = starts σ (k+1) W := by
  simpa [swapRows] using Sail.unchanged e.fixes_all

lemma symm : Aligned k W G π σ :=
  ⟨by rw [e.same];exact e.sub,fun i hi => (e.agree i hi).symm⟩

lemma shift (hi : i ∈ starts σ (k+1) W) {t : ℕ} (ht : 0 < t) (ht' : t ≤ k+1) :
    path π i t = path σ (swapRows σ π i) t := by
  simpa [swapRows] using moved e.fixes_all (mem_starts.mp hi) ht ht'

lemma unchanged (hi : i ∈ starts σ (k+1) W) (hx : i ∉ G) {t : ℕ} (ht : t ≤ k+1) :
    path π i t = path σ i t := by
  by_cases h : t = 0
  · simp [h]
  rw [e.shift hi (Nat.pos_of_ne_zero h) ht,e.fixes i hx]

lemma exterior : spare σ k G ⊆ spare π k G := by
  intro w hw
  refine mem_spare.mpr fun i hi t => ?_
  by_cases ht : t.val = 0
  · rw [ht];exact mem_spare.mp hw _ hi 0
  rw [e.shift (e.sub hi) (Nat.pos_of_ne_zero ht) t.isLt.le]
  exact mem_spare.mp hw _ (e.fixes.take hi) t

lemma spares : spare π k G = spare σ k G := Subset.antisymm e.symm.exterior e.exterior

end Aligned

end Bulk.Yard

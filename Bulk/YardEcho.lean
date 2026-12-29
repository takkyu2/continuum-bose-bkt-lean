module

public import Bulk.YardAligned

/-! # The boundary variables of a rearrangement -/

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


structure Echo (k : ℕ) (W G : Finset (Fin n)) (σ π : Perm (Fin n))
    (P Q : Paths n j) : Prop extends Aligned k W G σ π where
  row : ∀ i ∈ G, P i 0 = Q i 0
  back : ∀ i ∈ spare σ k G, P i = Q i

namespace Echo

variable (e : Echo k W G σ π P Q)
include e

lemma symm : Echo k W G π σ Q P :=
  ⟨e.toAligned.symm,fun i hi => (e.row i hi).symm,
    fun i hi => (e.back i (e.spares ▸ hi)).symm⟩

lemma head (hi : i ∈ starts σ (k+1) W) : start Q i = start P i := by
  by_cases hx : i ∈ G
  · exact (e.row _ hx).symm
  have hm := free e.sub hi hx 0
  simp only [Fin.val_zero,Sail.zero] at hm
  rw [Gate.start,Gate.start,e.back _ hm]

lemma endpt (hi : i ∈ starts σ (k+1) W) :
    stop π Q (k+1) i = stop σ P (k+1) (swapRows σ π i) := by
  rw [stop,stop,e.shift hi (Nat.succ_pos _) le_rfl,e.back _ (terminal e.sub (e.fixes_all.take hi))]

lemma other (hi : i ∈ starts σ (k+1) W) (hx : i ∉ G) :
    strip π k Q i = strip σ k P i := by
  funext t
  rw [strip,strip,e.unchanged hi hx t.isLt.le,e.back _ (free e.sub hi hx t)]

lemma more (hs : G ⊆ I) (hi : I ⊆ starts σ (k+1) W) :
    spare π k I = spare σ k I := by
  have hh : Aligned k W I σ π := ⟨hi,fun i h => e.agree i fun hw => h (hs hw)⟩
  exact hh.spares

end Echo

end Bulk.Yard

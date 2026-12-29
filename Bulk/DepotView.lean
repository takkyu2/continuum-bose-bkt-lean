module

public import Bulk.DepotShape

/-! # All exterior endpoints are functions of the common chart -/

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


def fill (ha : a+1 = (k+1)*(j+1)) (e : Aligned k W G σ π)
    (Z : Paths (spare σ k G).card j) (X : G → Space) (M : G → Vec Space a) :=
  lay e Z (group ha X M)

lemma fixed (ha : a+1 = (k+1)*(j+1)) (e : Aligned k W G σ π)
    (Z : Paths (spare σ k G).card j) (X : G → Space) (M : G → Vec Space a)
    (hi : i ∈ G ∨ i ∈ spare σ k G) :
    fill ha e Z X M i 0 = head σ k G Z X i := by
  by_cases hh : i ∈ G
  · have he := read_front e Z (group ha X M) ⟨i,hh⟩ 0
    simp only [Fin.val_zero,Sail.zero] at he
    rw [fill,he,head,dite_eq_left hh]
    exact front_zero ha _ _
  have hw := hi.resolve_left hh
  rw [head,dite_eq_right hh,dite_eq_left hw]
  have he := read_rear e Z (group ha X M) ((Fen.index _).symm ⟨i,hw⟩)
  rw [label,Equiv.apply_symm_apply] at he
  exact congrFun he 0

lemma follow (e : Aligned k W G σ π) (hi : i ∈ G) :
    path π i (k+1) = path σ (π i) k := by
  rw [e.shift (e.sub hi) (Nat.succ_pos _) le_rfl,show k.succ = 1+k by omega,Sail.add]
  simp [path,swapRows]

lemma view (ha : a+1 = (k+1)*(j+1)) (e : Aligned k W G σ π)
    (Z : Paths (spare σ k G).card j) (X : G → Space) (M : G → Vec Space a) :
    let Y := head σ k G Z X
    View k W G σ Y (endAt σ k Y) Z π (fill ha e Z X M) := by
  refine ⟨e,fun i hi => fixed ha e Z X M (.inl hi),?_,?_⟩
  · intro i hi
    have hf := terminal e.symm.sub (e.symm.sub hi)
    rw [e.spares] at hf
    rw [stop,fixed ha e Z X M (.inr hf),follow e hi,endAt]
  funext u
  exact read_rear e Z (group ha X M) u

end Bulk.Depot

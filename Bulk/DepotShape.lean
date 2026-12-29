module

public import Bulk.DepotMap
public import Bulk.DepotPair

/-! # Assembling a configuration from strings and untouched legs -/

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


def lay (e : Aligned k W G σ π) (Z : Paths (spare σ k G).card j)
    (A : G → Paths (k+1) j) : Paths n j :=
  Sum.elim (fun u : Front G k => A u.1 u.2) Z ∘ (line e).symm

lemma read_front (e : Aligned k W G σ π) (Z : Paths (spare σ k G).card j)
    (A : G → Paths (k+1) j) (i : G) (t : Fin (k+1)) :
    lay e Z A (path π i t.val) = A i t := by
  change lay e Z A (line e (.inl (i,t))) = _
  rw [lay,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

lemma read_rear (e : Aligned k W G σ π) (Z : Paths (spare σ k G).card j)
    (A : G → Paths (k+1) j) (u : Rear σ k G) :
    lay e Z A (label σ k G u) = Z u := by
  change lay e Z A (line e (.inr u)) = _
  rw [lay,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

lemma read_strip (e : Aligned k W G σ π) (Z : Paths (spare σ k G).card j)
    (A : G → Paths (k+1) j) (i : G) :
    strip π k (lay e Z A) i = A i := funext (read_front e Z A i)

lemma front_zero (ha : a+1 = (k+1)*(j+1)) (x : Space) (w : Vec Space a) :
    insideRow ha x w 0 0 = x := by
  rw [insideRow,Canal.first,Fin.cons_zero]

def head (σ : Perm (Fin n)) (k : ℕ) (G : Finset (Fin n))
    (Z : Paths (spare σ k G).card j) (X : G → Space) (i : Fin n) :=
  if hi : i ∈ G then X ⟨i,hi⟩ else
    if hw : i ∈ spare σ k G then Z ((Fen.index _).symm ⟨i,hw⟩) 0 else 0

def endAt (σ : Perm (Fin n)) (k : ℕ) (X : Fin n → Space) (i : Fin n) :=
  X (path σ i k)

lemma head_first (Z : Paths (spare σ k G).card j) (X : G → Space) :
    first G (head σ k G Z X) = X := by
  funext i
  rw [Lane.first,head,dite_eq_left i.property]

end Bulk.Depot

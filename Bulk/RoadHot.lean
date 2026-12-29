module

public import Bulk.RoadErase

/-! # Controlling the number of sites with too many marked terminals -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Road
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open Cove Porch Sail Basin Quay
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}
variable {π : Perm (Fin n)} {i w' : Fin n} {N : ℝ}
open Gate Wire
variable {F : Fin n → Space} {I W : Finset (Fin n)} {P : Finset (Fin m)} {o : Space}


def region (L A : ℝ) (o : Space) (F : Fin n → Space) (W : Finset (Fin n)) :=
  W.filter fun i => torusNorm L (F i-o) < 2*A

def hot (L A D : ℝ) (O : Fin m → Space) (F : Fin n → Space) (W : Finset (Fin n)) :=
  univ.filter fun l => D < ((region L A (O l) F W).card:ℝ)

lemma hot_cost (ho : Cane.Separated L A O) (ha : 0 < A) (D : ℝ)
    (F : Fin n → Space) (W : Finset (Fin n)) :
    (hot L A D O F W).card * D ≤ ((pool L A O F ∩ W).card:ℝ) := by
  let P := hot L A D O F W
  let f := fun l => region L A (O l) F W
  have he : P.biUnion f ⊆ pool L A O F ∩ W := by
    intro i hi
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hi
    obtain ⟨hi,hx⟩ := mem_filter.mp hl
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,l,hx⟩,hi⟩
  have hs : (P : Set (Fin m)).PairwiseDisjoint f := by
    intro i hi l hl h
    rw [Function.onFun,disjoint_left]
    intro a hai hal
    exact h (Cane.unique ho ha (mem_filter.mp hai).2 (mem_filter.mp hal).2)
  have hc : ((P.biUnion f).card:ℝ) ≤ ((pool L A O F ∩ W).card:ℝ) := Nat.cast_le.mpr (card_le_card he)
  rw [card_biUnion hs,Nat.cast_sum] at hc
  refine le_trans ?_ hc
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun l hl => (mem_filter.mp hl).2.le

end Bulk.Road

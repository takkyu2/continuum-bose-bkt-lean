module

public import Bulk.RoadPack
public import Bulk.RoadHot

/-! # A uniform supply outside a small family of sites -/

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


def patch (L R : ℝ) (o : Space) (F : Fin n → Space) (I : Finset (Fin n)) :=
  I.filter fun i => torusNorm L (F i-o) < 3*R

def retain (L R : ℝ) (O : Fin m → Space) (F : Fin n → Space) (I : Finset (Fin n))
    (P : Finset (Fin m)) :=
  I \ P.biUnion fun l => patch L R (O l) F I

lemma retained (hs : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → b ≤ torusNorm L (F i-F l))
    (hb : 0 < b) (hr : b ≤ R) (hl : b ≤ L) (O : Fin m → Space) (P : Finset (Fin m)) :
    (I.card:ℝ) ≤ (retain L R O F I P).card + (P.card:ℝ)*packing R b := by
  let f := fun l => patch L R (O l) F I
  have h₁ : ((P.biUnion f).card:ℝ) ≤ ∑ l ∈ P, ((f l).card:ℝ) := by
    exact_mod_cast card_biUnion_le
  have h₂ (l) : ((f l).card:ℝ) ≤ packing R b :=
    pack (F:=F) (o:=O l) (fun _ h => (mem_filter.mp h).2)
      (fun i hi j hj => hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) hb hr hl
  have h₃ := h₁.trans (sum_le_sum fun l _ => h₂ l)
  rw [sum_const,nsmul_eq_mul] at h₃
  have he : I ⊆ retain L R O F I P ∪ P.biUnion f := by
    intro i hi;by_cases h : i ∈ P.biUnion f
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  refine le_trans ?_ (add_le_add le_rfl h₃)
  exact_mod_cast (card_le_card he).trans (card_union_le _ _)

lemma clean (ho : Cane.Separated L A O) (ha : 0 < A) (hD : 0 < D)
    (hs : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → b ≤ torusNorm L (F i-F l))
    (hb : 0 < b) (hr : b ≤ R) (hl : b ≤ L) (hi : 2*N ≤ I.card)
    (hc : M * packing R b ≤ D*N)
    (hw : ((pool L A O F ∩ W).card:ℝ) < M) :
    N ≤ (retain L R O F I (hot L A D O F W)).card := by
  have hp := packing_pos (hb.trans_le hr) hb
  have he := (hot_cost ho ha D F W).trans hw.le
  have hh := (mul_le_mul_of_nonneg_right he hp.le).trans hc
  have ht := retained hs hb hr hl O (hot L A D O F W)
  apply le_of_mul_le_mul_left _ hD
  linarith only [mul_le_mul_of_nonneg_left (hi.trans ht) hD.le,hh]

end Bulk.Road

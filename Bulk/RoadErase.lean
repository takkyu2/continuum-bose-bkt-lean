module

public import Bulk.RoadPool

/-! # An exponential estimate for erasures caused by close marked endpoints -/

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


def erased (L b : ℝ) (F : Fin n → Space) (I W : Finset (Fin n)) :=
  Watch.selected I (Watch.collision (group L b F)) W

lemma neighborhood (hh : 3*R+b ≤ 2*A)
    (hx : ∀ i ∈ I, ∃ l, torusNorm L (F i-O l) < 3*R) (hb : 0 < b) :
    I.biUnion (group L b F) ⊆ pool L A O F := by
  intro u hu
  obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hu
  obtain ⟨l,hl⟩ := hx i hi
  refine mem_filter.mpr ⟨mem_univ _,l,?_⟩
  unfold Shoal.Inside
  linarith [(mem_filter.mp hu).2,triangle L (F u) (F i) (O l)]

lemma erasures (hw : UnitLaw (markWeight α (ι:=Fin n))) (hb : 0 < b)
    (ho : Cane.Separated L A O) (ha : 0 < A) (hh : 3*R+b ≤ 2*A)
    (hx : ∀ i ∈ I, ∃ l, torusNorm L (F i-O l) < 3*R)
    (hs : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → b ≤ torusNorm L (F i-F l))
    (hp : population L A O F ≤ D) (N : ℝ) :
    chance (markWeight α) (fun W => N ≤ ((erased L b F I W).card:ℝ)) ≤
      Real.exp (Real.exp 1 * (D*α^2)-N) := by
  have he := Watch.collisions (S:=I) (D:=group L b F) hw (fun i _ => self_group _ hb _ _)
    (fun i hi l hl h => separate hb (hs i hi l hl h)) N
  have ht := (Nat.cast_le.mpr (card_le_card (neighborhood hh hx hb))).trans
    ((pool_cap ho ha F).trans hp)
  exact he.trans (Real.exp_le_exp.mpr (by gcongr))

end Bulk.Road

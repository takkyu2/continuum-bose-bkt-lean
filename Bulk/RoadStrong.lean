module

public import Bulk.RoadThin

/-! # Surviving marks, with graph degree controlled at the terminal -/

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


def Isolated (L b : ℝ) (F : Fin n → Space) (W : Finset (Fin n)) (i : Fin n) :=
  ∀ l ∈ W, i ≠ l → b ≤ torusNorm L (F l-F i)

def close (L r : ℝ) (F : Fin n → Space) (W : Finset (Fin n)) (i : Fin n) :=
  W.filter fun l => torusNorm L (F l-F i) ≤ 5*r

def Light (L r b D : ℝ) (π : Perm (Fin n)) (Y : Paths n j) (k : ℕ)
    (W : Finset (Fin n)) (i : Fin n) :=
  let I := starts π k W
  i ∈ I ∧ Isolated L (b/3) (start Y) I i ∧ Isolated L (b/3) (stop π Y k) I i ∧
    ((close L r (stop π Y k) I i).card:ℝ) ≤ D

def strong (L h R r s H b D : ℝ) (o : Space) (k : ℕ) (π : Perm (Fin n)) (Y : Paths n j)
    (W : Finset (Fin n)) :=
  univ.filter fun i => Fits L h R r s H o k π Y i ∧ Light L r b D π Y k W i

lemma isolate (hi : i ∈ I) (hw : i ∈ W) (h : i ∉ erased L b F I W)
    {V : Finset (Fin n)} (hv : V ⊆ W) : Isolated L (b/3) F V i := by
  intro l hl he
  by_contra! hx
  exact h (mem_filter.mpr ⟨hi,hw,l,mem_filter.mpr ⟨mem_univ _,hx.le⟩,he,hv hl⟩)

lemma degree (hr : 5*r+3*R ≤ 2*A) (hx : ∃ l, torusNorm L (F i-O l) < 3*R)
    (hi : i ∈ retain L R O F I (hot L A D O F W))
    {V : Finset (Fin n)} (hv : V ⊆ W) :
    ((close L r F V i).card:ℝ) ≤ D := by
  obtain ⟨l,hl⟩ := hx
  obtain ⟨hi,hd⟩ := mem_sdiff.mp hi
  have h : ((region L A (O l) F W).card:ℝ) ≤ D := by
    by_contra! he
    exact hd (mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,he⟩,mem_filter.mpr ⟨hi,hl⟩⟩)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) h
  intro u hu
  obtain ⟨hu,he⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hv hu,by linarith [triangle L (F u) (F i) (O l)]⟩

end Bulk.Road

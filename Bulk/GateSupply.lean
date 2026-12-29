module

public import Bulk.GatePay

/-! # Many eligible strings before sampling labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gate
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


lemma supply (hh : 0 < h) (hb : 0 < b) (hl : b ≤ L) (hH : 0 < H)
    (ho : Cane.Separated L A O) (ha : 0 < A) (hr : 3*r ≤ 2*A)
    (hs : 2*R+s ≤ 2*A) (hu : 0 ≤ s)
    (hg : Port.Good L R b s (2*N) O k π Y)
    (hp : 2 * seen L h A b O (k+1) Y ≤ H*N) :
    Many L h R r s H b N O (k+1) π Y := by
  obtain ⟨S,hc,hg,_⟩ := hg
  have hx (i) (hi : i ∈ S) : Mast.At L A O (start Y i) := by
    obtain ⟨l,hl⟩ := (hg i hi).2.1
    exact ⟨l,Cane.inside_mono hl (by linarith)⟩
  have hy (i) (hi : i ∈ S) : Mast.At L A O (stop π Y (k+1) i) := by
    obtain ⟨l,hl⟩ := (hg i hi).2.1
    change torusNorm L (start Y i-O l) < 2*R at hl
    have he : torusNorm L (stop π Y (k+1) i-start Y i) < s := (hg i hi).2.2.1
    refine ⟨l,?_⟩
    unfold Shoal.Inside
    linarith [triangle L (stop π Y (k+1) i) (start Y i) (O l)]
  have h₁ := paid (H:=H) hh hb hl ho ha hr hx hy (fun i hi => (hg i hi).2.2.2.2)
  refine ⟨S.filter (cheap L h r H π Y (k+1)),?_,?_⟩
  · apply le_of_mul_le_mul_left _ hH
    linarith only [h₁,hp,mul_le_mul_of_nonneg_left hc hH.le]
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  obtain ⟨hl,⟨a,ha⟩,hw,ht,hsep⟩ := hg i hi
  exact ⟨⟨a,hl,ha,hw,ht,he⟩,fun l hli => hsep l (mem_filter.mp hli).1⟩

end Bulk.Gate

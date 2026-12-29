module

public import Bulk.DialBoard

/-! # Transport supply from the two endpoint tests -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dial
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Basin
variable {z₁ z₂ : Point} {X : ℝ}
open Avenue
variable {θ ζ y₀ J W₀ : ℝ}
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}
variable {U₁ U₂ : Fin n → Space} {S : Finset G} {F : Fit ha v C R L h r s A H}


lemma Grid.supply (hG : Grid g L B P) (F : Fit ha v C R L h r s A H)
    (q : ℝ) (l : ℕ) (he : Legal L h r s H k E G U₁ U₂ σ π)
    (w : Vertex g)
    (hc : ¬Drop c (pool L B (Avenue.center P) G U₁ U₂ π) S (Rail.index w)) :
    Rail.Supply (board F q B P g l E G S U₁ U₂ σ) π c w := by
  unfold Drop at hc
  obtain ⟨I,hI,hc⟩ := exists_subset_card_eq (not_lt.mp hc)
  let f : G ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨I.map f,(card_map ..).trans hc,?_⟩
  intro i hi
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hi
  obtain ⟨hu,hu'⟩ := mem_sdiff.mp (hI ht)
  obtain ⟨hx,hy⟩ := (mem_filter.mp hu).2
  have hw := (hG.sites le_rfl).place (index_mem w) hx
  simp only [Rail.Capable,Rail.Valid,Rail.site,board,table,show f t = t.val from rfl,
    hw,embed_index]
  refine ⟨trivial,fun d e => ⟨⟨⟨t,rfl,hu'⟩,(he.2 t).start,index_mem w,hx⟩,(he.2 t).stop,?_⟩⟩
  have hh := hG.length (w,Rail.direction d) e
  rw [Choice.torusNorm_sub_comm] at hh
  exact lt_of_le_of_lt (triangle L _ (site P w) _) (lt_of_lt_of_le
    (add_lt_add_of_lt_of_le (show torusNorm L (U₂ (π ↑t)-site P w) < 3*B from hy) hh)
    (by linarith))

end Bulk.Dial

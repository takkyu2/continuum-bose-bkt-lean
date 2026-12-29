module

public import Bulk.AvenueCell

/-! # Select a positive fraction of sites with disjoint enlarged balls -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Avenue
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


def Sparse (L X : ℝ) (Z : Fin m → Space) (S : Finset (Fin m)) :=
  ∀ i ∈ S, ∀ w ∈ S, i ≠ w → 8*X ≤ torusNorm L (Z i-Z w)

lemma greedy (hb : 0 < B) (hx : B ≤ X) (hl : B ≤ L)
    {Z : Fin m → Space} {S : Finset (Fin m)}
    (hs : ∀ i ∈ S, ∀ w ∈ S, i ≠ w → B ≤ torusNorm L (Z i-Z w)) :
    ∃ J ⊆ S, (S.card:ℝ) ≤ J.card * Road.packing (3*X) B ∧ Sparse L X Z J := by
  have ht := hb.trans_le hx
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|⟨i,hi⟩
    · exact ⟨∅,by simp [he,Sparse]⟩
    let U := S.filter fun w => torusNorm L (Z w-Z i) < 8*X
    have hi' : i ∈ U := by
      have hh := Choice.torusNorm_le L 0 0
      rw [period_zero,add_zero,norm_zero] at hh
      exact mem_filter.mpr ⟨hi,by rw [sub_self];linarith⟩
    have hU : U ⊆ S := filter_subset ..
    have hu : (U.card:ℝ) ≤ Road.packing (3*X) B :=
      Road.pack (F:=Z) (o:=Z i) (fun w hw => by linarith [(mem_filter.mp hw).2])
        (fun _ hm _ hn => hs _ (hU hm) _ (hU hn)) hb (by linarith) hl
    have he : S \ U ⊂ S := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hi)).2 hi'⟩
    obtain ⟨J,hj,hc,hp⟩ := ih _ he (fun _ hm _ hn => hs _ (he.1 hm) _ (he.1 hn))
    have hn : i ∉ J := fun hi => (mem_sdiff.mp (hj hi)).2 hi'
    refine ⟨insert i J,insert_subset hi (hj.trans he.1),?_,?_⟩
    · have hh : (S.card:ℝ) = (S \ U).card + (U.card:ℝ) := by
        exact_mod_cast (card_sdiff_add_card_eq_card hU).symm
      rw [card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
      linarith only [hh,hc,hu]
    have hd (w : Fin m) (hw : w ∈ J) : 8*X ≤ torusNorm L (Z w-Z i) := by
      obtain ⟨hw,hw'⟩ := mem_sdiff.mp (hj hw)
      exact le_of_not_gt fun hh => hw' (mem_filter.mpr ⟨hw,hh⟩)
    intro w hw u hu hne
    rcases mem_insert.mp hw with hw'|hw'
    · rcases mem_insert.mp hu with hu'|hu'
      · exact (hne (hw'.trans hu'.symm)).elim
      rw [hw',Choice.torusNorm_sub_comm];exact hd u hu'
    rcases mem_insert.mp hu with hu'|hu'
    · rw [hu'];exact hd w hw'
    exact hp w hw' u hu' hne

end Bulk.Avenue

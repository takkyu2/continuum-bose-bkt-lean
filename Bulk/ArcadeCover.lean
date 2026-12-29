module

public import Bulk.ArcadeMix

/-! # A packing estimate for an arbitrary replacement point -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Arcade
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
open Dial
variable {D₁ κ₀ : ℝ}


open Road (packing)
lemma pack {I : Finset ι} {U : ι → Space} (ho : ∀ i ∈ I, torusNorm L (U i-o) < 3*R)
    (hs : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → b ≤ torusNorm L (U i-U l))
    (hb : 0 < b) (hr : b ≤ R) (hl : b ≤ L) : (I.card:ℝ) ≤ packing R b := by
  have hL := hb.trans_le hl
  have hR := hb.trans_le hr
  have ht : 0 < (3*R)^2 := by positivity
  have he : √((3*R)^2) = 3*R := Real.sqrt_sq (by positivity)
  have hh := sum_heat (show 2*(b/4) < L by linarith) ht (show 0 < b/4 by positivity)
    (by rw [he];linarith) U I (fun i hi l hli h => by linarith [hs i hi l hli h]) o
  have hu := le_trans (sum_le_sum (s:=I) (fun i hi => reach hL ht (x:=U i) (y:=o)
    (s:=1) (by rw [he,one_mul,Choice.torusNorm_sub_comm];exact (ho i hi).le))) hh
  have hk := Packing.K_pos
  have hp := portion_pos 1
  have hc := crest_pos ht
  rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hu
  unfold crest at hu
  rw [he] at hu
  unfold packing
  field_simp at hu ⊢
  linarith


def Crowd (L r D : ℝ) (Y : ι → Space) (G : Finset ι) :=
  ∀ i ∈ G, ((G.filter fun w => torusNorm L (Y w - Y i) ≤ 5*r).card:ℝ) ≤ D

lemma cover {Y : ι → Space} {G V : Finset ι} (hr : 0 < r)
    (hc : Crowd L r D Y G) (hv : V ⊆ G) :
    ∃ J ⊆ V, (V.card:ℝ) ≤ J.card * D ∧
      ∀ i ∈ J, ∀ w ∈ J, i ≠ w → r ≤ torusNorm L (Y i-Y w) := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with he|⟨i,hi⟩
    · exact ⟨∅,by simp [he]⟩
    let U := V.filter fun w => torusNorm L (Y w-Y i) < r
    have hi' : i ∈ U := by
      have hh := Choice.torusNorm_le L 0 0
      rw [period_zero,add_zero,norm_zero] at hh
      exact mem_filter.mpr ⟨hi,by rw [sub_self];linarith⟩
    have hU : U ⊆ V := filter_subset ..
    have hu : (U.card:ℝ) ≤ D := by
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hc i (hv hi))
      intro w hw
      exact mem_filter.mpr ⟨hv (hU hw),by linarith [(mem_filter.mp hw).2]⟩
    have he : V \ U ⊂ V := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hi)).2 hi'⟩
    obtain ⟨J,hj,hc,hp⟩ := ih _ he (he.1.trans hv)
    have hn : i ∉ J := fun hi => (mem_sdiff.mp (hj hi)).2 hi'
    refine ⟨insert i J,insert_subset hi (hj.trans he.1),?_,?_⟩
    · have hh : (V.card:ℝ) = (V \ U).card + (U.card:ℝ) := by
        exact_mod_cast (card_sdiff_add_card_eq_card hU).symm
      rw [card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
      linarith only [hh,hc,hu]
    have hd (w : ι) (hw : w ∈ J) : r ≤ torusNorm L (Y w-Y i) := by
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


def limit (D : ℝ) := (packing 2 1 + 1)*D + 1

lemma limit_ge (hD : 0 ≤ D) : D ≤ limit D := by
  unfold limit
  nlinarith [Road.packing_pos (show (0:ℝ) < 2 by norm_num) zero_lt_one]

lemma Crowd.ball {Y : ι → Space} {G : Finset ι} (hc : Crowd L r D Y G)
    (hr : 0 < r) (hl : r ≤ L) (hD : 0 ≤ D) (z : Space) :
    ((G.filter fun w => torusNorm L (Y w - z) ≤ 5*r).card:ℝ) + 1 ≤ limit D := by
  obtain ⟨J,hj,hm,hs⟩ := cover hr hc (filter_subset _ _ :
    (G.filter fun w => torusNorm L (Y w-z) ≤ 5*r) ⊆ G)
  have hp := pack (o:=z) (R:=2*r) (fun i hi => by linarith [(mem_filter.mp (hj hi)).2])
    hs hr (by linarith) hl
  rw [show packing (2*r) r = packing 2 1 by unfold packing;field_simp] at hp
  unfold limit
  nlinarith

end Bulk.Arcade

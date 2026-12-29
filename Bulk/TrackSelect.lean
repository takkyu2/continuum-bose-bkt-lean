module

public import Bulk.GaugeIntegral
public import Bulk.JunctionBoth

/-! # A separated subfamily for the periodic grid -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Track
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
open Dial Gauge
variable {P₀ : ℝ} {J₀ : Walk.Risk n j} {W₁ : Finset (Vertex g)}


omit [NeZero g] in
lemma choose (hb : 0 < B) (hx : B ≤ X) (hl : 0 < L) (hl' : B ≤ L)
    (hG : Dial.Grid g L B P₀) (hI : I ⊆ region g 1) (hi : I.Nonempty) :
    ∃ (m : ℕ) (Z : Fin m → Space), 0 < m ∧ (I.card:ℝ) ≤ m*Road.packing (3*X) B ∧
      Cane.Separated L X Z ∧ (∀ i, ∃ z ∈ I, Z i = Avenue.center P₀ z) := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let Y : Fin I.card → Space := fun i => Avenue.center P₀ (e i)
  have hh (i : Fin I.card) (_ : i ∈ univ) (w : Fin I.card) (_ : w ∈ univ) (he : i ≠ w) :
      B ≤ torusNorm L (Y i-Y w) := by
    refine le_trans (by linarith [hG.lo] : B ≤ 10*P₀) (Avenue.far (hb.trans_le hG.lo) hl
      (show 10*P₀*((g:ℝ)^1) ≤ L by rw [pow_one,hG.fits])
      (hI (e i).property) (hI (e w).property) ?_)
    exact fun h => he (e.injective (Subtype.ext h))
  obtain ⟨J,_,hm,hj⟩ := greedy hb hx hl' hh
  rw [card_univ,Fintype.card_fin] at hm
  refine ⟨J.card,Fen.selectB Y J,?_,hm,separate ?_,fun i =>
    ⟨_,(e (Fen.index J i)).property,rfl⟩⟩
  · by_contra! h
    have hc : (0:ℝ) < I.card := by exact_mod_cast card_pos.mpr hi
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at hm
    exact hc.not_ge hm
  intro i _ w _ he
  refine hj _ (Fen.index J i).property _ (Fen.index J w).property ?_
  exact fun h => he ((Fen.index J).injective (Subtype.ext h))

end Bulk.Track

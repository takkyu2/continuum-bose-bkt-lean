module

public import Bulk.HearthCriterion
public import Bulk.ArcadeRoom

/-! # Counting first and last terminals around a point -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Hearth
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
open Gate (start)
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
variable {X Y : Fin n → Space} {Z : Paths (Yard.spare σ k G).card j}
open Yard
variable {V₁ V₂ : Finset Space} {ξ : ℝ} {O : Finset (Fin n)}


def capacity (D : ℝ) := Road.packing 3 1 * D

lemma capacity_pos (hd : 0 < D) : 0 < capacity D :=
  mul_pos (Road.packing_pos (by norm_num) one_pos) hd

lemma near (hr : 0 < r) (hl : r ≤ L) (hd : 0 ≤ D) (hc : Arcade.Crowd L r D Y I)
    (hs : J ⊆ I) (he : ∀ i ∈ J, torusNorm L (Y i-z) ≤ 8*r) :
    (J.card:ℝ) ≤ capacity D := by
  obtain ⟨O,ho,hm,hp⟩ := Arcade.cover hr hc hs
  have hb := Road.pack (o:=z) (R:=3*r) (fun i hi => by linarith [he i (ho hi)])
    hp hr (by linarith) hl
  rw [show Road.packing (3*r) r = Road.packing 3 1 by unfold Road.packing;field_simp] at hb
  exact hm.trans (mul_le_mul_of_nonneg_right hb hd)

lemma fence (hr : 0 < r) (hl : r ≤ L) (hd : 0 ≤ D) (hc : Arcade.Crowd L r D Y I)
    (hx : Arcade.Apart L b X I) (hm : ∀ i ∈ I, torusNorm L (Y i-X i) ≤ r)
    (hi : i ∈ I) :
    Forge.Fence L b (capacity D) (X i) (Kiln.wall L r (I.image X) (X i)) := by
  constructor
  · let J := I.filter fun w => torusNorm L (X w-X i) ≤ 7*r
    have hJ := near (z:=X i) hr hl hd hc (show J ⊆ I from filter_subset ..)
      (fun w hw => by
        obtain ⟨hw,h⟩ := mem_filter.mp hw
        linarith [triangle L (Y w) (X w) (X i),hm w hw])
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (le_trans
      (Nat.cast_le.mpr (card_image_le (f:=X) (s:=J))) hJ)
    intro z hz
    obtain ⟨hz,_,he⟩ := mem_filter.mp hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem X (mem_filter.mpr ⟨hw,he⟩)
  · intro p hp z hz he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp hz).1
    exact hx u hu w hw fun h => he (congrArg X h.symm)
  intro p hp
  obtain ⟨hp,he,_⟩ := mem_filter.mp hp
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
  exact hx _ hi w hw fun h => he (congrArg X h.symm)

end Bulk.Hearth

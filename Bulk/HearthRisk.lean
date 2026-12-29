module

public import Bulk.HearthValid
public import Bulk.HearthMeas

/-! # Deficiency of the physically tested rows -/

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


def ready (L h B r u H b D ε : ℝ) (o : Space) (k : ℕ) (W I : Finset (Fin n))
    (π : Perm (Fin n)) (P : Paths n j) :=
  (Road.strong L h B r u H b D o (k+1) π P W).filter fun i => Low L h r ε k I π P i

def lack (L h B r s u H b D ε : ℝ) (o : Space) (c k : ℕ) (W : Finset (Fin n))
    (π : Perm (Fin n)) (P : Paths n j) :=
  ∃ I, Peak L h r s H b D k W π P I ∧ (ready L h B r u H b D ε o k W I π P).card < c

lemma lack_meas (L h B r s u H b D ε : ℝ) (o : Space) (c k : ℕ)
    (W : Finset (Fin n)) (π : Perm (Fin n)) :
    MeasurableSet {P : Paths n j | lack L h B r s u H b D ε o c k W π P} := by
  simp only [lack,Set.ofPred_exists,Set.ofPred_and]
  refine MeasurableSet.iUnion fun I => (peak_meas ..).inter ?_
  simp only [ready,Road.strong,filter_filter]
  refine measurableSet_lt (Survive.measurable_card_filter univ fun i => ?_) measurable_const
  simp only [Set.ofPred_and]
  exact ((fits_meas ..).inter (light_meas ..)).inter (low_meas ..)

lemma singleton_admit (hh : 0 < h) (ht : u ≤ s*√(((k+1:ℕ):ℝ)*duration h j)) (hr : u ≤ r)
    {o : Space} (he : i ∈ Road.strong L h B r u H b D o (k+1) π P W) :
    Admit L h r s H b D k W π P {i} := by
  obtain ⟨hf,hl⟩ := (mem_filter.mp he).2
  intro w hw
  obtain rfl := mem_singleton.mp hw
  exact ⟨hl,fun t a => (hf.2.2.2.1 t a).trans hr,hf.2.2.1.le.trans ht,
    (fee_le hh ..).trans hf.2.2.2.2.1,(fee_le hh ..).trans hf.2.2.2.2.2⟩

lemma poor (a₁ : View k W G σ X Y Z π P)
    (hg : Both L h r s H b D ε k W I π P G) (hh : 0 < h)
    (ht : u ≤ s*√(((k+1:ℕ):ℝ)*duration h j)) (hr : u ≤ r) (hu : u ≤ B)
    {O : Point → Space} {z : Point} (hc : short c (pool L B O G X Y π) z) :
    lack L h B r s u H b D ε (O z) c k W π P := by
  refine ⟨I,hg.1,lt_of_le_of_lt (le_trans (card_le_card ?_) (card_image_le (f:=Subtype.val))) hc⟩
  intro i hi
  obtain ⟨hi,hl⟩ := mem_filter.mp hi
  have hw : i ∈ G := hg.2.2 {i} ⟨singleton_admit hh ht hr hi,fun w hw => (mem_singleton.mp hw).symm ▸ hl⟩
    (mem_singleton_self _)
  obtain ⟨hf,_⟩ := (mem_filter.mp hi).2
  exact mem_image.mpr ⟨(⟨i,hw⟩ : G),mem_filter.mpr ⟨mem_univ _,
    by rw [← a₁.origin _ hw];exact hf.2.1,
    by rw [← a₁.dest _ hw];exact Gate.near hf hu⟩,rfl⟩

end Bulk.Hearth

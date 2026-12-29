module

public import Bulk.YardValid

/-! # All strong rows of the original configuration enter the largest set -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Yard
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}


lemma Peak.includes (hg : Peak L h r s H b D k W π P G) (hh : 0 < h)
    (ht : u ≤ s*√(((k+1:ℕ):ℝ)*duration h j)) (hr : u ≤ r) {o : Space}
    (he : i ∈ Road.strong L h B r u H b D o (k+1) π P W) : i ∈ G := by
  obtain ⟨hf,hl⟩ := (mem_filter.mp he).2
  refine hg.2 {i} ?_ (mem_singleton_self i)
  intro w hw
  obtain rfl := mem_singleton.mp hw
  exact ⟨hl,fun t a => (hf.2.2.2.1 t a).trans hr,hf.2.2.1.le.trans ht,
    (fee_le hh ..).trans hf.2.2.2.2.1,(fee_le hh ..).trans hf.2.2.2.2.2⟩

def poor (L h B r u H b D : ℝ) (c k : ℕ) (W : Finset (Fin n)) (O : Point → Space)
    (π : Perm (Fin n)) (P : Paths n j) (z : Point) :=
  (Road.strong L h B r u H b D (O z) (k+1) π P W).card < c

lemma View.poor (a₁ : View k W G σ X Y Z π P)
    (hg : Peak L h r s H b D k W π P G) (hh : 0 < h)
    (ht : u ≤ s*√(((k+1:ℕ):ℝ)*duration h j)) (hr : u ≤ r) (hu : u ≤ B)
    {O : Point → Space} {z : Point}
    (hc : short c (pool L B O G X Y π) z) :
    poor L h B r u H b D c k W O π P z := by
  unfold Yard.poor
  refine lt_of_le_of_lt (le_trans (card_le_card ?_) (card_image_le (f:=Subtype.val))) hc
  intro i hi
  have hw := hg.includes hh ht hr hi
  obtain ⟨hf,_⟩ := (mem_filter.mp hi).2
  exact mem_image.mpr ⟨(⟨i,hw⟩ : G),mem_filter.mpr ⟨mem_univ _,
    by rw [← a₁.origin _ hw];exact hf.2.1,
    by rw [← a₁.dest _ hw];exact Gate.near hf hu⟩,rfl⟩

end Bulk.Yard

module

public import Bulk.LanePiece

/-! # Separated sites and their available matching rows -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lane
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
variable {Z : Finset Point} {O : Point → Space} {X Y : Fin n → Space} {S : Finset G}


def pool (L B : ℝ) (O : Point → Space) (G : Finset (Fin n)) (X Y : Fin n → Space)
    (π : Perm (Fin n)) (z : Point) : Finset G :=
  univ.filter fun i => Near L (2*B) O z (X i) ∧ Near L (3*B) O z (Y (π i))

lemma pools (hs : Sites L B t Z O) (G : Finset (Fin n)) (X Y : Fin n → Space)
    (π : Perm (Fin n)) {z w : Point} (hz : z ∈ Z) (hw : w ∈ Z) (hne : z ≠ w) :
    Disjoint (pool L B O G X Y π z) (pool L B O G X Y π w) := by
  rw [disjoint_left]
  exact fun _ hi hi' => hne (hs.unique z hz w hw _ (mem_filter.mp hi).2.1 (mem_filter.mp hi').2.1)

lemma supply (F : Fit ha v C R L h r s A H) (q : ℝ) (l : ℕ)
    (hs : Sites L B t Z O) (he : Legal L h r s H k E G X Y σ π)
    {z : Point} (hz : z ∈ Z) (hc : c ≤ (pool L B O G X Y π z \ S).card) :
    (table F q B l E Z O G S X Y σ).Supply c π z := by
  obtain ⟨I,hI,hc⟩ := exists_subset_card_eq hc
  let e : G ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨I.map e,?_,(card_map ..).trans hc,?_⟩
  · intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hi
    have hx := (mem_filter.mp (mem_sdiff.mp (hI hw)).1).2.1
    exact mem_filter.mpr ⟨mem_univ _,hs.place hz hx⟩
  intro i hi d
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hi
  obtain ⟨hu,hu'⟩ := mem_sdiff.mp (hI hw)
  obtain ⟨hx,hy⟩ := (mem_filter.mp hu).2
  simp only [Table.Eligible,table,show e w = w.val from rfl,hs.place hz hx]
  exact ⟨⟨⟨w,rfl,hu'⟩,(he.2 w).start,hz,hx⟩,(he.2 w).stop,z,hz,d,rfl,hy⟩

end Bulk.Lane

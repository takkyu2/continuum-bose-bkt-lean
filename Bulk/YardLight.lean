module

public import Bulk.YardEcho

/-! # Separation and terminal crowding survive every reassignment of rows -/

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


lemma Echo.light (e : Echo k W G σ π P Q)
    (hi : Road.Light L r b D σ P (k+1) W i)
    (hw : Road.Light L r b D σ P (k+1) W (swapRows σ π i)) :
    Road.Light L r b D π Q (k+1) W i := by
  obtain ⟨hm,hx,_,_⟩ := hi
  obtain ⟨_,_,hy,hc⟩ := hw
  simp only [Road.Light,e.same]
  refine ⟨hm,?_,?_,?_⟩
  · intro w h he
    rw [e.head h,e.head hm]; exact hx w h he
  · intro w h he
    rw [e.endpt h,e.endpt hm]
    exact hy _ (e.fixes_all.take h) (fun hh => he ((swapRows σ π).injective hh))
  refine le_trans (Nat.cast_le.mpr ?_) hc
  refine card_le_card_of_injOn (swapRows σ π) ?_ (swapRows σ π).injective.injOn
  intro w h
  obtain ⟨hw,hn⟩ := mem_filter.mp h
  rw [e.endpt hw,e.endpt hm] at hn
  exact mem_filter.mpr ⟨e.fixes_all.take hw,hn⟩

end Bulk.Yard

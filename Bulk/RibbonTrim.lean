module

public import Bulk.RibbonFlow

/-! # Eliminate a vertex of a closed line by joining its adjacent links -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
open scoped NNReal
variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)

  {π : Perm ι} {A : Finset ι} {i p : ι}

def invariant (π : Perm ι) (A : Finset ι) := ∀ j, π j ∈ A ↔ j ∈ A

def skip (π : Perm ι) (i p : ι) := π * swap i p
def pool (t : ι → ℝ≥0) (i p : ι) := Function.update t p (t p+t i+1)

lemma skip_inv (h : invariant π A) (hi : i ∈ A) (hp : π p = i) :
    invariant (skip π i p) (A.erase i) := by
  have hp' : p ∈ A := (h p).mp (by rwa [hp])
  have ht : skip π i p i = i := by simp [skip,hp]
  intro j
  rw [mem_erase,mem_erase]
  have he : skip π i p j = i ↔ j = i := by
    conv_lhs => rhs; rw [← ht]
    exact (skip π i p).injective.eq_iff
  exact and_congr (not_congr he) ((h _).trans (swapped_mem hi hp'))

lemma pool_mono {t s : ι → ℝ≥0} (h : t ≤ s) (i p : ι) : pool t i p ≤ pool s i p := by
  intro j
  by_cases hj : j = p
  · simpa [pool,hj] using add_le_add (add_le_add (h p) (h i)) (le_refl (1:ℝ≥0))
  simpa [pool,hj] using h j

lemma route_fixed (hi : i ∈ A) (he : π i = i) (t : ι → ℝ≥0) (X : ι → S) (y : S) :
    route G π t A (Function.update X i y) =
      G.link (t i) y y * route G π t (A.erase i) X := by
  rw [route,← mul_prod_erase _ _ hi,he,Function.update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have hn := (mem_erase.mp hj).1
  have hp : π j ≠ i := fun e => hn (π.injective (e.trans he.symm))
  rw [Function.update_of_ne hn,Function.update_of_ne hp]

lemma route_skip (hi : i ∈ A) (hp : π p = i) (hh : p ∈ A) (hn : p ≠ i)
    (t : ι → ℝ≥0) (X : ι → S) (y : S) :
    route G π t A (Function.update X i y) =
      (G.link (t p) (X p) y * G.link (t i) y (X (π i))) *
        route G π t ((A.erase i).erase p) X := by
  have he : π i ≠ i := fun a => hn (π.injective (hp.trans a.symm))
  rw [route,← mul_prod_erase _ _ hi,← mul_prod_erase _ _ (mem_erase.mpr ⟨hn,hh⟩),
    hp,Function.update_self,Function.update_of_ne he,Function.update_of_ne hn,
    ← mul_assoc,mul_comm (G.link (t i) _ _)]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  obtain ⟨hj,hi⟩ := mem_erase.mp hj
  have hh : π j ≠ i := fun e => hj (π.injective (e.trans hp.symm))
  rw [Function.update_of_ne (mem_erase.mp hi).1,Function.update_of_ne hh]

lemma route_pool (hh : p ∈ A) (hn : p ≠ i) (π : Perm ι)
    (t : ι → ℝ≥0) (X : ι → S) :
    route G (skip π i p) (pool t i p) (A.erase i) X =
      G.link (t p+t i+1) (X p) (X (π i)) * route G π t ((A.erase i).erase p) X := by
  rw [route,← mul_prod_erase _ _ (mem_erase.mpr ⟨hn,hh⟩),show pool t i p p = t p + t i + 1 by simp [pool],show skip π i p p = π i by simp [skip]]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  obtain ⟨hj,hi⟩ := mem_erase.mp hj
  simp [skip,pool,hj,swap_apply_of_ne_of_ne (mem_erase.mp hi).1 hj]

end Bulk.Ribbon

module

public import Bulk.LawsSplit

/-! # Fixing the tagged orbit while rerouting all remaining labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

open Flock

variable [Fintype ι] [DecidableEq ι] {i : ι} {C : Finset ι} {π : Perm ι}
    {e : Fin m ↪ ι} {σ : Perm (Fin m)}

def Outside (C : Finset ι) (e : Fin m ↪ ι) :=
  ∀ x, x ∉ C ↔ ∃ j, e j = x

lemma outside_exists (C : Finset ι) : ∃ e : Fin (Fintype.card ι-C.card) ↪ ι, Outside C e := by
  let S := univ \ C
  have hs : Fintype.card S = Fintype.card ι-C.card := by
    rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ C),card_univ]
  let d : Fin (Fintype.card ι-C.card) ≃ S := (Fintype.equivFinOfCardEq hs).symm
  let e : Fin (Fintype.card ι-C.card) ↪ ι := ⟨fun j => d j,Subtype.val_injective.comp d.injective⟩
  refine ⟨e,fun x => ⟨fun hx => ?_,?_⟩⟩
  · let a : S := ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩
    exact ⟨d.symm a,congrArg Subtype.val (d.apply_symm_apply a)⟩
  rintro ⟨j,rfl⟩
  exact (mem_sdiff.mp (d j).2).2

lemma Outside.off (he : Outside C e) (j : Fin m) : e j ∉ C := (he _).mpr ⟨_,rfl⟩

lemma Outside.fixed (he : Outside C e) (τ : Perm (Fin m)) {l : ι} (hl : l ∈ C) :
    turn e.injective τ l = l := by
  apply turn_off
  intro h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact he.off j hl

lemma hold (hp : orbit π i = C) {τ : Perm ι} (hτ : ∀ l ∈ C, τ l = l) :
    orbit (τ * π) i = C := by
  subst C
  have he {x : ι} (hx : π.SameCycle i x) : (τ * π) x = π x :=
    hτ _ ((BoseGas2D.Gas.Tag.mem _ _ _).mpr (Perm.sameCycle_apply_right.mpr hx))
  ext k
  rw [BoseGas2D.Gas.Tag.mem,BoseGas2D.Gas.Tag.mem]
  constructor
  · intro h
    exact propagate h (p:=fun x => π.SameCycle i x) .rfl fun x hx => by
      rw [he hx,Perm.sameCycle_apply_right]; exact hx
  intro h
  exact (propagate h (p:=fun x => π.SameCycle i x ∧ (τ * π).SameCycle i x)
    ⟨.rfl,.rfl⟩ fun x hx => ⟨Perm.sameCycle_apply_right.mpr hx.1,by
      rw [← he hx.1,Perm.sameCycle_apply_right];exact hx.2⟩).2

lemma Outside.orbit_iff (he : Outside C e) (τ : Perm (Fin m)) :
    orbit (turn e.injective τ * π) i = C ↔ orbit π i = C := by
  have h (l) (hl : l ∈ C) := he.fixed τ hl
  refine ⟨fun h' => ?_,fun h' => hold h' h⟩
  have hi : ∀ l ∈ C, (turn e.injective τ)⁻¹ l = l := fun l hl =>
    Perm.inv_eq_iff_eq.mpr (h l hl).symm
  simpa only [inv_mul_cancel_left] using hold h' hi

end Bulk.PD

module

public import Bulk.FlockReturns

/-! # Reordering the returns without changing the law -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Wire Classical

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    {π : Perm ι} {P : Finset ι} {x y z : ι} {d : J → ι} {σ : Perm J}

omit [Fintype ι] in
lemma lift_exists (hd : Function.Injective d) (σ : Perm J) :
    ∃ u : Perm ι, (∀ i, u (d i) = d (σ i)) ∧ ∀ i ∉ pins d, u i = i := by
  let g (τ : Perm J) (x : ι) := if h : ∃ i, d i = x then d (τ h.choose) else x
  have hitLabel (τ : Perm J) (i : J) : g τ (d i) = d (τ i) := by
    have h : ∃ z, d z = d i := ⟨_,rfl⟩
    rw [show g τ (d i) = d (τ h.choose) from dite_eq_left h,hd h.choose_spec]
  have off (τ : Perm J) (i : ι) (hi : i ∉ pins d) : g τ i = i := by
    exact dite_eq_right fun h => hi (Finset.mem_image.mpr ⟨h.choose,Finset.mem_univ _,h.choose_spec⟩)
  have inv (τ : Perm J) (x : ι) : g τ.symm (g τ x) = x := by
    by_cases h : x ∈ pins d
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      rw [hitLabel,hitLabel,τ.symm_apply_apply]
    rw [off _ _ h,off _ _ h]
  exact ⟨⟨g σ,g σ.symm,inv σ,inv σ.symm⟩,hitLabel σ,off σ⟩

def turn (hd : Function.Injective d) (σ : Perm J) := (lift_exists hd σ).choose

omit [Fintype ι] in
lemma turn_label (hd : Function.Injective d) (σ : Perm J) (i : J) :
    turn hd σ (d i) = d (σ i) := (lift_exists hd σ).choose_spec.1 i

omit [Fintype ι] in
lemma turn_off (hd : Function.Injective d) (σ : Perm J) (i : ι) (hi : i ∉ pins d) :
    turn hd σ i = i := (lift_exists hd σ).choose_spec.2 i hi

lemma reroute {T : Finset ι} (hd : Function.Injective d) (σ : Perm J)
    (h : Red π (pins d) T x) : Red (turn hd σ * π) (pins d) T (turn hd σ x) := by
  induction h with
  | start p hp => exact .start _ hp
  | pass i hi _ ih =>
    rw [turn_off hd σ i hi] at ih
    exact .pass _ hi ih

lemma Reads.turn (h : Reads π d σ) (hd : Function.Injective d) (τ : Perm J) :
    Reads (Flock.turn hd τ * π) d (τ * σ) := by
  intro i
  have he := reroute hd τ (h i)
  rw [turn_label] at he
  exact he

lemma invariant {V : Type*} {v : ι → V} {w : Perm ι → ℝ} (hw : UniformAt v w)
    (hd : Function.Injective d) (he : ∀ i j, v (d i) = v (d j)) (σ : Perm J) (π : Perm ι) :
    w (turn hd σ * π) = w π := by
  refine hw.equal fun i => ?_
  rw [Perm.mul_apply]
  generalize π i = z
  by_cases h : z ∈ pins d
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    rw [turn_label]
    exact he _ _
  rw [turn_off hd σ z h]

end Bulk.Flock

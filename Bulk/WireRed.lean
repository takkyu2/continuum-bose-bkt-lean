module

public import Bulk.WireFirst

/-! # The color carried from a selected pin up to the next pin -/

@[expose] public section
noncomputable section

open Equiv Matrix
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

inductive Red (π : Perm ι) (P T : Finset ι) : ι → Prop where
  | start (p : ι) (hp : p ∈ T) : Red π P T (π p)
  | pass (i : ι) (hi : i ∉ P) (hr : Red π P T i) : Red π P T (π i)

variable {π : Perm ι} {P T : Finset ι}

omit [Fintype ι] [DecidableEq ι] in
lemma red_step (π : Perm ι) (P T : Finset ι) (i : ι) :
    Red π P T (π i) ↔ i ∈ T ∨ (i ∉ P ∧ Red π P T i) := by
  constructor
  · intro h
    generalize hi : π i = j at h
    cases h with
    | start p hp => exact Or.inl ((π.injective hi).symm ▸ hp)
    | pass k hk h => exact Or.inr ((π.injective hi).symm ▸ And.intro hk h)
  · rintro (h|⟨hi,h⟩)
    · exact .start _ h
    · exact .pass _ hi h

lemma Red.active (ht : T ⊆ P) {i : ι} (h : Red π P T i) : i ∈ Wire.active π P := by
  induction h with
  | start p hp => exact (stable_active _ _ _).mpr (pins_active π P (ht hp))
  | pass k _ _ ih => exact (stable_active _ _ _).mpr ih

open Classical in
def ink (π : Perm ι) (P T : Finset ι) (i : ι) : ℝ :=
  if Red π P T i then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
lemma ink_mem (π : Perm ι) (P T : Finset ι) (i : ι) :
    0 ≤ ink π P T i ∧ ink π P T i ≤ 1 := by
  unfold ink
  split_ifs <;> norm_num

omit [Fintype ι] in
lemma ink_step (π : Perm ι) (ht : T ⊆ P) (i : ι) :
    ink π P T (π i) = if i ∈ P then (if i ∈ T then 1 else 0) else ink π P T i := by
  have he := red_step π P T i
  have hi : i ∈ T → i ∈ P := fun h => ht h
  unfold ink
  split_ifs <;> grind

theorem ink_support (π : Perm ι) (ht : T ⊆ P) :
    Supported (active π P) (ink π P T) := by
  intro i hi
  exact ite_eq_right fun h => hi (h.active ht)

lemma ink_widen (π : Perm ι) (ht : T ⊆ P) (i : ι) :
    ink π P T (π i) =
      if i ∈ P ∪ (active π P)ᶜ then (if i ∈ T then 1 else 0) else ink π P T i := by
  rw [ink_step π ht]
  by_cases h : i ∈ active π P
  · simp only [Finset.mem_union,Finset.mem_compl,h,not_true_eq_false,or_false]
  · have hi : i ∉ P := fun e => h (pins_active π _ e)
    have h1 : i ∉ T := fun e => hi (ht e)
    simp only [Finset.mem_union,Finset.mem_compl,hi,h,h1,not_false_eq_true,
      or_true,↓reduceIte,ink_support π ht i h]

lemma transport {x g : ι → ℝ} (h : Covered π P) (ht : T ⊆ P)
    (hg : ∀ i, g (π i) = if i ∈ P then (if i ∈ T then 1 else 0) else g i) :
    ∑ i, g i * x i = ∑ p ∈ T, suffix π P x (π p) := by
  let y := suffix π P x
  have he (i : ι) : g i * x i =
      g i * y i - g (π i) * y (π i) + if i ∈ T then y (π i) else 0 := by
    have hy : y i = x i + (if i ∈ P then 0 else y (π i)) := h.recurrence x i
    rw [hg,hy]
    have hp : i ∈ T → i ∈ P := fun hi => ht hi
    split_ifs <;> first | ring1 | grind
  have hp : ∑ i, g (π i) * y (π i) = ∑ i, g i * y i :=
    Equiv.sum_comp π (fun i => g i * y i)
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hp,sub_self,zero_add,← Finset.sum_filter]
  simp [y]

/-- Total red mass arriving at the set of pins. -/
theorem ink_sum (π : Perm ι) (ht : T ⊆ P) :
    ∑ i ∈ P, ink π P T i = (T.card:ℝ) := by
  let g := ink π P T
  have he (i : ι) : (if i ∈ P then g i else 0) =
      g i - g (π i) + if i ∈ T then 1 else 0 := by
    have hs := ink_step π ht i
    change g (π i) = if i ∈ P then _ else g i at hs
    have hp : i ∈ T → i ∈ P := fun hi => ht hi
    rw [hs]
    split_ifs <;> first | ring1 | grind
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => he i
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Equiv.sum_comp π g,
    sub_self,zero_add,← Finset.sum_filter,← Finset.sum_filter] at e
  simpa [g] using e

end Bulk.Wire

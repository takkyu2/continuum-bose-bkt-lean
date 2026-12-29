module

public import Bulk.WireEnergy

/-! # Reverse trajectories determining the colors at the cuts -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [DecidableEq ι]

/-- The outputs consulted when recovering the color at pin j. -/
inductive Read (π : Perm ι) (P : Finset ι) (j : ι) : ι → Prop where
  | here : Read π P j j
  | back (i : ι) (hi : i ∉ P) (hn : Read π P j (π i)) : Read π P j i

variable {π τ : Perm ι} {P T : Finset ι} {j k a b i : ι}

omit [DecidableEq ι] in
lemma Read.pin (h : Read π P j i) (hi : i ∈ P) : i = j := by
  cases h with
  | here => rfl
  | back _ hn _ => exact False.elim (hn hi)

omit [DecidableEq ι] in
lemma Read.unique (hj : j ∈ P) (hk : k ∈ P) (h : Read π P j i) (h' : Read π P k i) :
    j = k := by
  induction h with
  | here => exact h'.pin hj
  | back i hi hn ih =>
    cases h' with
    | here => exact False.elim (hi hk)
    | back _ _ ht => exact ih ht

def Quiet (π : Perm ι) (P : Finset ι) (j a b : ι) : Prop :=
  ¬Read π P j a ∧ ¬Read π P j b

lemma Quiet.fix (h : Quiet π P j a b) (hi : Read π P j i) : swap a b i = i := by
  exact swap_apply_of_ne_of_ne (by rintro rfl; exact h.1 hi) (by rintro rfl; exact h.2 hi)

lemma Read.swap (hi : Read π P j i) (h : Quiet π P j a b) :
    Read (Equiv.swap a b * π) P j i := by
  induction hi with
  | here => exact .here
  | back i hn he ih => exact .back i hn (by rw [Perm.mul_apply,h.fix he]; exact ih)

lemma Quiet.flip (h : Quiet π P j a b) : Quiet (swap a b * π) P j a b := by
  have he (i : ι) (hi : Read (swap a b * π) P j i) : Read π P j i := by
    induction hi with
    | here => exact .here
    | back i hn ht ih =>
      have h1 := h.fix ih
      simp only [Perm.mul_apply,swap_apply_self] at h1 ih
      exact .back i hn (by rw [h1];exact ih)
  exact ⟨fun hi => h.1 (he a hi),fun hi => h.2 (he b hi)⟩

@[simp] lemma quiet_swap (π : Perm ι) (P : Finset ι) (j a b : ι) :
    Quiet (swap a b * π) P j a b ↔ Quiet π P j a b := by
  exact ⟨fun h => by simpa [← mul_assoc] using h.flip, Quiet.flip⟩

lemma Quiet.eq (h : Quiet π P j a b) (hi : Read π P j i) :
    Read (swap a b * π) P j i := hi.swap h

lemma quiet_congr (h : Quiet π P j a b) (i : ι) :
    Read (swap a b * π) P j i ↔ Read π P j i := by
  exact ⟨fun t => by simpa [← mul_assoc] using t.swap h.flip,h.eq⟩

lemma Quiet.red (h : Quiet π P j a b) (hr : Red π P T i) (hi : Read π P j i) :
    Red (swap a b * π) P T i := by
  induction hr with
  | start i ht =>
    have he := Red.start (π := swap a b * π) (P := P) i ht
    rwa [Perm.mul_apply,h.fix hi] at he
  | pass i hn _ ih =>
    have he := Red.pass i hn (ih (.back i hn hi))
    rwa [Perm.mul_apply,h.fix hi] at he

lemma Quiet.ink (h : Quiet π P j a b) (T : Finset ι) :
    Wire.ink (swap a b * π) P T j = Wire.ink π P T j := by
  have h1 : Red (swap a b * π) P T j ↔ Red π P T j :=
    ⟨fun hr => by simpa [← mul_assoc] using h.flip.red hr .here,fun hr => h.red hr .here⟩
  unfold Wire.ink
  split_ifs <;> grind

open Classical in
def touches (π : Perm ι) (P : Finset ι) (a b : ι) :=
  P.filter fun j => ¬Quiet π P j a b

omit [DecidableEq ι] in
@[simp] lemma mem_touches :
    j ∈ touches π P a b ↔ j ∈ P ∧ ¬Quiet π P j a b := by simp [touches]

@[simp] lemma touches_swap (π : Perm ι) (P : Finset ι) (a b : ι) :
    touches (swap a b * π) P a b = touches π P a b := by ext; simp

lemma touches_le (π : Perm ι) (P : Finset ι) (a b : ι) :
    (touches π P a b).card ≤ 2 := by
  classical
  let f := fun i => P.filter fun j => Read π P j i
  have hc (i : ι) : (f i).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro j hj k hk
    obtain ⟨hj,t⟩ := Finset.mem_filter.mp hj
    obtain ⟨hk,t'⟩ := Finset.mem_filter.mp hk
    exact Read.unique hj hk t t'
  have he : touches π P a b = f a ∪ f b := by
    ext j
    simp only [mem_touches,Quiet,Finset.mem_union,Finset.mem_filter,f]
    tauto
  rw [he]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hc _) (hc _))

variable [Fintype ι]

lemma ink_all (π : Perm ι) (P : Finset ι) (ht : T ⊆ P)
    (a b : ι) (hc : (touches π P a b).card < 2) (j : ι) (hj : j ∈ P) :
    ink (swap a b * π) P T j = ink π P T j := by
  classical
  by_cases h : Quiet π P j a b
  · exact h.ink T
  let u := fun i => ink (swap a b * π) P T i - ink π P T i
  have hh : ∑ i ∈ P, u i = 0 := by simp only [u,Finset.sum_sub_distrib,ink_sum _ ht,sub_self]
  have hz : ∑ i ∈ P, u i = u j := by
    refine Finset.sum_eq_single_of_mem j hj fun i hi hne => sub_eq_zero.mpr ?_
    have hq : Quiet π P i a b := by
      by_contra ho
      exact hne (Finset.card_le_one.mp (Nat.le_of_lt_succ hc)
        i (mem_touches.mpr ⟨hi,ho⟩) j (mem_touches.mpr ⟨hj,h⟩))
    exact hq.ink T
  exact sub_eq_zero.mp (hz.symm.trans hh)

end Bulk.Wire

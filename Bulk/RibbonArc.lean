module

public import Bulk.CutRank

/-! # Select disjoint stretches of a real permutation by a sparse set of marks -/

@[expose] public section
noncomputable section
open Equiv Finset
namespace Bulk.Ribbon
open BoseGas2D.Gas (orbit)
open BoseGas2D.Gas.Tag (mem)

variable {ι : Type} {π : Perm ι} {P : Finset ι} {k a b : ℕ} {i j : ι}

def step (π : Perm ι) (i : ι) (a : ℕ) := (π^a) i

@[simp] lemma step_zero (π : Perm ι) (i : ι) : step π i 0 = i := rfl

@[simp] lemma step_next (π : Perm ι) (i : ι) (a : ℕ) : step π i (a+1) = π (step π i a) := by
  rw [step,pow_succ',Perm.mul_apply]; rfl

lemma step_add (π : Perm ι) (i : ι) (a b : ℕ) :
    step π i (a+b) = step π (step π i a) b := by
  rw [step,add_comm,pow_add,Perm.mul_apply]; rfl

variable [DecidableEq ι]

def arc (π : Perm ι) (k : ℕ) (i : ι) := (range k).image fun a => step π i (a+1)

lemma arc_mem : j ∈ arc π k i ↔ ∃ a : ℕ, 0 < a ∧ a ≤ k ∧ step π i a = j := by
  constructor
  · rintro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact ⟨a+1,Nat.succ_pos _,mem_range.mp ha,rfl⟩
  · rintro ⟨a,ha,hk,rfl⟩
    cases a with
    | zero => omega
    | succ a => exact mem_image.mpr ⟨a,mem_range.mpr hk,rfl⟩

def active (π : Perm ι) (P : Finset ι) (k : ℕ) := P.filter fun i => Disjoint (arc π k i) P

lemma active_mem : i ∈ active π P k ↔ i ∈ P ∧ Disjoint (arc π k i) P := mem_filter

lemma active_sub (π : Perm ι) (P : Finset ι) (k : ℕ) : active π P k ⊆ P :=
  filter_subset _ _

lemma avoid (hi : i ∈ active π P k) (ha : 0 < a) (hb : a ≤ k) :
    step π i a ∉ P :=
  disjoint_left.mp (active_mem.mp hi).2 (arc_mem.mpr ⟨a,ha,hb,rfl⟩)

lemma earlier (hi : i ∈ active π P k) (hj : j ∈ P) (ha : a ≤ k)
    (he : step π i a = step π j b) : a ≤ b := by
  by_contra! h
  apply avoid hi (show 0 < a-b by omega) (by omega)
  have ht : step π i (a-b) = j := (π^b).injective (by
    change step π (step π i (a-b)) b = step π j b
    rw [← step_add,Nat.sub_add_cancel h.le,he])
  rwa [ht]

lemma unique (hi : i ∈ active π P k) (hj : j ∈ active π P k) (ha : a ≤ k) (hb : b ≤ k)
    (he : step π i a = step π j b) : i = j ∧ a = b := by
  have e := le_antisymm (earlier hi (active_sub _ _ _ hj) ha he)
    (earlier hj (active_sub _ _ _ hi) hb he.symm)
  subst b
  exact ⟨(π^a).injective he,rfl⟩

lemma arc_disjoint (hi : i ∈ active π P k) (hj : j ∈ active π P k) (hne : i ≠ j) :
    Disjoint (arc π k i) (arc π k j) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨a,_,ha,rfl⟩ := arc_mem.mp hx
  obtain ⟨b,_,hb,he⟩ := arc_mem.mp hy
  exact hne (unique hi hj ha hb he.symm).1

lemma endpoint_out (hi : i ∈ active π P k) (hj : j ∈ active π P k) :
    step π i (k+1) ∉ arc π k j := by
  intro h
  obtain ⟨b,hb,hk,e⟩ := arc_mem.mp h
  cases b with
  | zero => omega
  | succ b =>
    simp only [step_next] at e
    have hh := (unique hi hj le_rfl (Nat.le_of_succ_le hk) (π.injective e.symm)).2
    omega

variable [Fintype ι]

lemma length_gt (hi : i ∈ active π P k) : k < (orbit π i).card := by
  have h : (range (k+1)).image (step π i) ⊆ orbit π i := by
    intro j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    rw [mem,step,Perm.sameCycle_pow_right]
  have he : Set.InjOn (step π i) (range (k+1)) := by
    intro a ha b hb e
    exact (unique hi hi (Nat.lt_succ_iff.mp (mem_range.mp ha))
      (Nat.lt_succ_iff.mp (mem_range.mp hb)) e).2
  have hh := card_le_card h
  rwa [card_image_of_injOn he,card_range] at hh

lemma no_early (hl : k < (orbit π i).card) (hj : j ∈ arc π k i) : j ≠ i := by
  intro e
  subst j
  obtain ⟨a,ha,hk,he⟩ := arc_mem.mp hj
  have h : orbit π i ⊆ (range a).image (step π i) := by
    intro x hx
    refine Wire.propagate (mem π i x |>.mp hx)
      (p:=fun y => y ∈ (range a).image (step π i))
      (mem_image.mpr ⟨0,mem_range.mpr ha,rfl⟩) ?_
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [← step_next]
    by_cases h' : b+1=a
    · rw [h',he]
      exact mem_image.mpr ⟨0,mem_range.mpr ha,rfl⟩
    exact mem_image.mpr ⟨b+1,mem_range.mpr (by have := mem_range.mp hb; omega),rfl⟩
  exact hl.not_ge ((card_le_card h).trans (card_image_le.trans ((card_range _).le.trans hk)))

end Bulk.Ribbon

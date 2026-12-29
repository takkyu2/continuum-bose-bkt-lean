module

public import Bulk.RibbonArc

/-! # Exchanging two marked successors preserves the collection of eligible starts -/

@[expose] public section
noncomputable section
open Equiv Finset
namespace Bulk.Ribbon

variable {ι : Type} [DecidableEq ι] {π : Perm ι} {P : Finset ι} {k a : ℕ} {i j x : ι}

lemma flip_step (hi : i ∈ P) (hj : j ∈ P) (hx : swap i j x ∈ active π P k)
    (ha : 0 < a) (hb : a ≤ k+1) :
    step (π * swap i j) x a = step π (swap i j x) a := by
  cases a with
  | zero => omega
  | succ a =>
    induction a with
    | zero => simp
    | succ a ih =>
      have he := avoid hx (show 0 < a+1 by omega) (by omega)
      have h₁ : step π (swap i j x) (a+1) ≠ i := fun e => he (e.symm ▸ hi)
      have h₂ : step π (swap i j x) (a+1) ≠ j := fun e => he (e.symm ▸ hj)
      rw [step_next,ih (by omega) (by omega),Perm.mul_apply,swap_apply_of_ne_of_ne h₁ h₂]
      rw [step_next π _ (a+1)]

lemma flip_arc (hi : i ∈ P) (hj : j ∈ P) (hx : swap i j x ∈ active π P k) :
    arc (π * swap i j) k x = arc π k (swap i j x) := by
  apply image_congr
  intro a ha
  exact flip_step hi hj hx (Nat.succ_pos _) (by have := mem_range.mp ha; omega)

lemma swapped_mem {S : Finset ι} (hi : i ∈ S) (hj : j ∈ S) :
    swap i j x ∈ S ↔ x ∈ S := by
  by_cases h : x = i
  · simp [h,hi,hj]
  by_cases g : x = j
  · simp [g,hi,hj]
  rw [swap_apply_of_ne_of_ne h g]

lemma flip_on (hi : i ∈ P) (hj : j ∈ P) (hx : swap i j x ∈ active π P k) :
    x ∈ active (π * swap i j) P k := by
  rw [active_mem,flip_arc hi hj hx]
  exact ⟨(swapped_mem hi hj).mp (active_sub _ _ _ hx),(active_mem.mp hx).2⟩

lemma flip_active (hi : i ∈ active π P k) (hj : j ∈ active π P k) :
    active (π * swap i j) P k = active π P k := by
  have h₁ := active_sub _ _ _ hi
  have h₂ := active_sub _ _ _ hj
  ext x
  rw [← swapped_mem (x:=x) hi hj]
  refine ⟨fun h => ?_,flip_on h₁ h₂⟩
  have hh := flip_on (π:=π * swap i j) (k:=k) (x:=swap i j x) h₁ h₂ (by simpa using h)
  simpa [mul_assoc] using hh

/-- A chain's heat factors are indexed by its starting label and its interior. -/
def sources (π : Perm ι) (k : ℕ) (i : ι) := insert i (arc π k i)

lemma sources_mem : j ∈ sources π k i ↔ ∃ a ≤ k, step π i a = j := by
  rw [sources,mem_insert,arc_mem]
  constructor
  · rintro (e|⟨r,_,hr,he⟩)
    · exact ⟨0,Nat.zero_le _,e.symm⟩
    exact ⟨r,hr,he⟩
  rintro ⟨a,ha,rfl⟩
  rcases Nat.eq_zero_or_pos a with h|h
  · left; simp [h]
  exact .inr ⟨_,h,ha,rfl⟩

lemma source_disjoint (hi : i ∈ active π P k) (hj : j ∈ active π P k) (hne : i ≠ j) :
    Disjoint (sources π k i) (sources π k j) := by
  rw [disjoint_left]
  intro y hx hy
  obtain ⟨a,ha,rfl⟩ := sources_mem.mp hx
  obtain ⟨b,hb,he⟩ := sources_mem.mp hy
  exact hne (unique hi hj ha hb he.symm).1

lemma enters (hy : π x ∈ arc π k i) : x ∈ sources π k i := by
  obtain ⟨a,ha,hb,he⟩ := arc_mem.mp hy
  cases a with
  | zero => omega
  | succ a =>
    rw [step_next] at he
    exact sources_mem.mpr ⟨a,Nat.le_of_succ_le hb,π.injective he⟩

lemma leaves (hi : i ∈ active π P k) (hj : j ∈ active π P k) (hne : i ≠ j)
    (hx : x ∈ sources π k i) : π x ∉ arc π k j :=
  fun he => disjoint_left.mp (source_disjoint hi hj hne) hx (enters he)

end Bulk.Ribbon

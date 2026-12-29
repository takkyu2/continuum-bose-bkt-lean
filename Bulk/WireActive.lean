module

public import Bulk.WireFluctuation

/-! # Exposing precisely the cycles that do not meet any pin -/

@[expose] public section
noncomputable section

open Equiv Matrix
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
def active (π : Perm ι) (P : Finset ι) : Finset ι :=
  Finset.univ.filter fun i => ∃ p ∈ P, π.SameCycle i p

variable {π : Perm ι} {P R : Finset ι}

@[simp] lemma mem_active {i : ι} :
    i ∈ active π P ↔ ∃ p ∈ P, π.SameCycle i p := by
  simp [active]

lemma pins_active (π : Perm ι) (P : Finset ι) : P ⊆ active π P :=
  fun i hi => mem_active.mpr ⟨i,hi,.rfl⟩

lemma active_mono (π : Perm ι) {Q : Finset ι} (h : P ⊆ Q) : active π P ⊆ active π Q := by
  intro i hi
  obtain ⟨p,hp,e⟩ := mem_active.mp hi
  exact mem_active.mpr ⟨p,h hp,e⟩

def Stable (π : Perm ι) (R : Finset ι) : Prop :=
  ∀ i, π i ∈ R ↔ i ∈ R

lemma stable_active (π : Perm ι) (P : Finset ι) : Stable π (active π P) := by
  intro i
  simp [Perm.sameCycle_apply_left]

lemma Stable.mem (h : Stable π R) {i j : ι} (he : π.SameCycle i j) : i ∈ R ↔ j ∈ R :=
  ⟨fun hi => propagate he (p := (· ∈ R)) hi (fun k => (h k).mpr),
   fun hj => propagate he.symm (p := (· ∈ R)) hj (fun k => (h k).mpr)⟩

lemma active_eq_iff :
    active π P = R ↔ P ⊆ R ∧ Stable π R ∧ Covered π (P ∪ Rᶜ) := by
  constructor
  · rintro rfl
    refine ⟨pins_active _ _,stable_active _ _,fun i => ?_⟩
    by_cases hi : i ∈ active π P
    · obtain ⟨j,hj,h⟩ := mem_active.mp hi
      exact ⟨j,Finset.mem_union_left _ hj,h⟩
    exact ⟨i,Finset.mem_union_right _ (Finset.mem_compl.mpr hi),.rfl⟩
  · rintro ⟨hp,hs,hc⟩
    ext i
    rw [mem_active]
    constructor
    · rintro ⟨j,hj,he⟩
      exact (hs.mem he).mpr (hp hj)
    · intro hi
      obtain ⟨j,hj,he⟩ := hc i
      exact ⟨j,(Finset.mem_union.mp hj).resolve_right fun hj =>
        Finset.mem_compl.mp hj ((hs.mem he).mp hi),he⟩

variable {V : Type*} {v : ι → V} {w : Perm ι → ℝ}

def split (v : ι → V) (R : Finset ι) (i : ι) : V × Bool := (v i,decide (i ∈ R))

open Classical in
def restrict (w : Perm ι → ℝ) (P R : Finset ι) (π : Perm ι) : ℝ :=
  if P ⊆ R ∧ Stable π R then w π else 0

omit [Fintype ι] in
lemma UniformAt.restrict (hw : UniformAt v w) (P R : Finset ι) :
    UniformAt (split v R) (Wire.restrict w P R) := by
  intro j k hjk π
  have h : v j = v k ∧ (j ∈ R ↔ k ∈ R) := by simpa [split] using hjk
  have hr (i : ι) : Equiv.swap j k i ∈ R ↔ i ∈ R := by
    simp only [Equiv.swap_apply_def]
    split_ifs <;> grind
  have he : Stable (Equiv.swap j k * π) R ↔ Stable π R := by
    simp only [Stable,Perm.mul_apply,hr]
  simp only [Wire.restrict,hw _ _ h.1,he]
  grind

open Classical in
lemma restrict_sum (w : Perm ι → ℝ) (P R : Finset ι) (F : Perm ι → ℝ) :
    (∑ π, if Covered π (P ∪ Rᶜ) then restrict w P R π * F π else 0) =
    ∑ π, if active π P = R then w π * F π else 0 := by
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [active_eq_iff,restrict]
  split_ifs <;> grind

/-- Any score centered separately on the retained outputs at each vertex can be
chosen using the set of retained edges. All other scores are zero. -/
theorem UniformAt.active_arcs (hw : UniformAt v w) (hn : ∀ π, 0 ≤ w π)
    (P : Finset ι) (x : Finset ι → ι → ℝ) (hc : ∀ R, Centered (split v R) (x R)) :
    (∑ π, w π * ∑ i ∈ P, suffix π (P ∪ (active π P)ᶜ) (x (active π P)) (π i)^2) ≤
      ∑ π, w π * ∑ i, x (active π P) i ^ 2 := by
  classical
  have H (R : Finset ι) : (∑ π, if active π P = R then w π *
      ∑ i ∈ P, suffix π (P ∪ Rᶜ) (x R) (π i)^2 else 0) ≤
      ∑ π, if active π P = R then w π * ∑ i, x R i ^ 2 else 0 := by
    rw [← restrict_sum w P R (fun π => ∑ i ∈ P, suffix π (P ∪ Rᶜ) (x R) (π i)^2),
      ← restrict_sum w P R (fun _ => ∑ i, x R i ^ 2)]
    have h0 (π : Perm ι) : 0 ≤ Wire.restrict w P R π := by
      unfold Wire.restrict
      split <;> simp [hn]
    refine le_trans ?_ ((hw.restrict P R).arcs h0 (hc R) (P ∪ Rᶜ))
    refine Finset.sum_le_sum fun π _ => ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_left fun _ _ _ => sq_nonneg _) (h0 _)
    · exact le_rfl
  have h := Finset.sum_le_sum (s := Finset.univ) fun R _ => H R
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Finset ι)))] at h
  simpa using h

end Bulk.Wire

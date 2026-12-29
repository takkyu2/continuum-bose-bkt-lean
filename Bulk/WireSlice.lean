module

public import Bulk.WireEnergy
public import Bulk.WireAverage

/-! # Condition on the union of the marked cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {P R : Finset ι} {w : Perm ι → ℝ}

def slice (w : Perm ι → ℝ) (P R : Finset ι) (π : Perm ι) :=
  law w P R π / mass w P R

lemma slice_support {π : Perm ι} (h : slice w P R π ≠ 0) :
    w π ≠ 0 ∧ active π P = R := by
  unfold slice law at h
  split at h <;> grind

lemma mass_nn (hn : ∀ π, 0 ≤ w π) (P R : Finset ι) : 0 ≤ mass w P R :=
  Finset.sum_nonneg fun _ _ => law_nn hn _ _ _

lemma slice_unit (hn : ∀ π, 0 ≤ w π) (hm : 0 < mass w P R) :
    UnitLaw (slice w P R) := by
  refine ⟨fun π => div_nonneg (law_nn hn _ _ _) hm.le,?_⟩
  simp only [slice,← Finset.sum_div]
  exact div_self hm.ne'

lemma slice_witness (hm : 0 < mass w P R) :
    ∃ π, w π ≠ 0 ∧ active π P = R := by
  by_contra! h
  have he : mass w P R = 0 := by
    refine Finset.sum_eq_zero fun π _ => ?_
    by_cases hw : w π = 0
    · simp [law,hw]
    · simp [law,h π hw]
  exact hm.ne' he

lemma avg_slice (w : Perm ι → ℝ) (P R : Finset ι) (F : Perm ι → ℝ) :
    avg (slice w P R) F = avg (law w P R) F / mass w P R := by
  simp only [avg,slice,div_mul_eq_mul_div,← Finset.sum_div]

lemma slices (hn : ∀ π, 0 ≤ w π) (P : Finset ι) (F : Perm ι → ℝ) :
    avg (mass w P) (fun R => avg (slice w P R) F) = avg w F := by
  have h (R : Finset ι) : mass w P R * avg (slice w P R) F = avg (law w P R) F := by
    rw [avg_slice]
    by_cases hm : mass w P R = 0
    · have he := (Finset.sum_eq_zero_iff_of_nonneg
        (fun π _ => law_nn hn P R π)).mp hm
      simp [hm,avg,fun π => he π (Finset.mem_univ _)]
    · exact mul_div_cancel₀ _ hm
  change ∑ R, mass w P R * avg (slice w P R) F = _
  simp_rw [h]
  simp only [avg,law,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

lemma UnitLaw.mass (hw : UnitLaw w) (P : Finset ι) : UnitLaw (Wire.mass w P) := by
  refine ⟨mass_nn hw.nn P,?_⟩
  simp only [Wire.mass,law]
  rw [Finset.sum_comm]
  simpa using hw.prob

lemma UnitLaw.sq {Ω : Type*} [Fintype Ω] {u : Ω → ℝ} (hu : UnitLaw u) (f : Ω → ℝ) :
    avg u f ^ 2 ≤ avg u (fun i => f i ^ 2) := by
  have h := hu.nonneg (f := fun i => (f i - avg u f)^2) (fun _ => sq_nonneg _)
  simp only [sub_sq] at h
  rw [avg_add,avg_sub,avg_right,avg_left,hu.const] at h
  linarith

end Bulk.Wire

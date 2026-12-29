module

public import Bulk.WireBranch

/-! # Closure under averaging with a transposed copy, in every output frame -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def frame (u : Perm ι → ℝ) (τ π : Perm ι) := u (τ * π)

def Robust (P T : Finset ι) (u : Perm ι → ℝ) := ∀ τ, Entropy P T (frame u τ)

variable {u : Perm ι → ℝ} {P T : Finset ι}

lemma UnitLaw.frame (hu : UnitLaw u) (τ : Perm ι) : UnitLaw (Wire.frame u τ) := by
  exact ⟨fun _ => hu.nn _, (Equiv.sum_comp (Equiv.mulLeft τ) u).trans hu.prob⟩

lemma avg_frame (u : Perm ι → ℝ) (a b : ι) (F : Perm ι → ℝ) :
    avg (frame u (swap a b)) F = avg u (fun π => F (swap a b * π)) := by
  refine Fintype.sum_bijective (Equiv.mulLeft (swap a b : Perm ι))
    (Equiv.mulLeft _).bijective _ _ fun π => ?_
  simp [frame,← mul_assoc]

omit [Fintype ι] in
lemma conj_switch (τ : Perm ι) (a b : ι) :
    swap a b * τ = τ * swap (τ⁻¹ a) (τ⁻¹ b) := by
  ext i
  simp only [Perm.mul_apply,swap_apply_def]
  have h (j : ι) : τ i = j ↔ i = τ⁻¹ j := (τ.eq_symm_apply).symm
  simp only [h]
  split_ifs <;> simp [Perm.inv_def]

lemma Robust.step (h : Robust P T u) (hu : UnitLaw u) (ht : T ⊆ P) (a b : ι) :
    Robust P T (half u (frame u (swap a b))) := by
  intro τ
  have h1 := (h τ).half (h (swap a b * τ)) (hu.frame _) (hu.frame _) ht (τ⁻¹ a) (τ⁻¹ b)
  refine h1 ?_
  intro F
  rw [← avg_frame]
  simp only [avg,frame,conj_switch τ a b,mul_assoc]

def point (τ π : Perm ι) : ℝ := if π = τ then 1 else 0

lemma point_unit (τ : Perm ι) : UnitLaw (point τ) := by
  refine ⟨fun π => by unfold point; split <;> norm_num,?_⟩
  simp [point]

lemma point_entropy (P T : Finset ι) (τ : Perm ι) : Entropy P T (point τ) := by
  have h (F : Perm ι → ℝ) : avg (point τ) F = F τ := by simp [avg,point,ite_mul]
  intro B hB
  rw [h,h,gap]
  rcases success_eq P T τ with e | e
  · simp [e]
  · simp only [e,Real.log_one,mul_zero,add_zero,one_mul,sub_nonpos,score,charge]
    have hs := Finset.sum_le_sum (fun i (hi : i ∈ P) => Real.log_le_sub_one_of_pos (hB τ i hi).1)
    simpa [Finset.sum_sub_distrib] using hs

lemma point_robust (P T : Finset ι) (σ : Perm ι) : Robust P T (point σ) := by
  intro τ
  rw [show frame (point σ) τ = point (τ⁻¹ * σ) from by
    ext π
    simp [frame,point,eq_inv_mul_iff_mul_eq]]
  exact point_entropy _ _ _

end Bulk.Wire

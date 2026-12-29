module

public import Bulk.WireFrame

/-! # Reversing the orientation of a wiring -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {V : Type*} {v : ι → V} {w : Perm ι → ℝ} {σ : Perm ι}

def backward (w : Perm ι → ℝ) (π : Perm ι) := w π⁻¹

@[simp] lemma active_inv (π : Perm ι) (P : Finset ι) : active π⁻¹ P = active π P := by
  ext i
  simp [Perm.sameCycle_inv]

omit [Fintype ι] in
lemma UniformAt.reverse (hw : UniformAt v w) (hf : Fixed v w σ) :
    UniformAt (v ∘ σ) (backward w) := by
  intro a b hab π
  have hn (τ : Perm ι) (h : w τ ≠ 0) : w (τ * swap a b) = w τ := by
    have he : v (τ a) = v (τ b) := (hf τ h a).trans (hab.trans (hf τ h b).symm)
    have he' := conj_switch τ (τ a) (τ b)
    simp only [Perm.inv_def,Equiv.symm_apply_apply] at he'
    rw [← he',hw _ _ he]
  simp only [backward,mul_inv_rev,swap_inv]
  by_cases hp : w π⁻¹ = 0
  · by_cases he : w (π⁻¹ * swap a b) = 0
    · rw [hp,he]
    · simpa [mul_assoc] using (hn _ he).symm
  exact hn _ hp

lemma law_inv (w : Perm ι → ℝ) (P R : Finset ι) (π : Perm ι) :
    law (backward w) P R π = law w P R π⁻¹ := by simp [law,backward]

@[simp] lemma mass_inv (w : Perm ι → ℝ) (P R : Finset ι) :
    mass (backward w) P R = mass w P R := by
  unfold mass
  simpa only [law_inv,Equiv.inv_apply] using Equiv.sum_comp (Equiv.inv (Perm ι)) (law w P R)

lemma avg_backward (w : Perm ι → ℝ) (F : Perm ι → ℝ) :
    avg (backward w) (fun π => F π⁻¹) = avg w F :=
  Equiv.sum_comp (Equiv.inv (Perm ι)) fun π => w π * F π

end Bulk.Wire

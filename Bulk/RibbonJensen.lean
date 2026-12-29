module

public import Bulk.RibbonClasses

/-! # Jensen's inequality restricted to the eligible labels -/

@[expose] public section
noncomputable section
open Equiv Finset
namespace Bulk.Ribbon
open Half
open BoseGas2D.Gas (orbit)
variable {ι V : Type} [Fintype ι] [DecidableEq ι] [DecidableEq V]
  (A : Finset ι) (v : ι → V)

def colour (i : ι) : Option V := if i ∈ A then some (v i) else none

omit [Fintype ι] [DecidableEq V] in
lemma separates {i j : ι} (hi : i ∈ A) (h : colour A v i = colour A v j) :
    j ∈ A ∧ v i = v j := by
  by_cases hj : j ∈ A
  · exact ⟨hj,by simpa [colour,hi,hj] using h⟩
  simp [colour,hi,hj] at h

lemma cmass_sum {C : Finset ι} (hc : C ⊆ A) (f : ℝ → ℝ) :
    ∑ i ∈ A, localMass (colour A v) C i * f (localMass (colour A v) C i) =
      ∑ j ∈ C, f (localMass (colour A v) C j) := by
  rw [← localMass_change (colour A v) C f]
  refine sum_subset (subset_univ _) fun i _ hi => ?_
  have he : blockOf (colour A v) i ∩ C = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
    exact hi (separates A v (hc h₂) (mem_filter.mp h₁).2.symm).1
  simp [localMass,he]

lemma cvx_class {C : Finset ι} (ha : 0 < A.card) (hc : C ⊆ A) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t)) :
    C.card * f ((C.card:ℝ)/A.card) ≤ ∑ i ∈ C, f (localMass (colour A v) C i) := by
  have hp : (0:ℝ) < A.card := by positivity
  let t := localMass (colour A v) C
  have h := hf.map_sum_le (t:=A) (p:=t) (w:=fun _ => (A.card:ℝ)⁻¹)
    (fun _ _ => by positivity) (by simp [hp.ne']) (fun i _ => localMass_unit _ _ _)
  have hh : ∑ i ∈ A, t i = C.card := by
    simpa [t] using cmass_sum A v hc (fun _ => 1)
  simp only [smul_eq_mul,← mul_sum] at h
  rw [hh,← div_eq_inv_mul,← div_eq_inv_mul] at h
  have hu := (le_div_iff₀ hp).mp h
  rw [mul_comm _ (A.card:ℝ),← mul_assoc,mul_div_cancel₀ _ hp.ne'] at hu
  exact hu.trans_eq (cmass_sum A v hc f)

lemma cvx_panel (π : Perm ι) (ha : 0 < A.card) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t)) :
    panel f π A A.card ≤ ∑ i ∈ A, f (localRatio (colour A v) π i) := by
  rw [panel,group π A (fun C => f (share C A A.card)),
    ← sum_fiberwise_of_maps_to (t:=classes π) (g:=orbit π)
      (fun i _ => mem_image_of_mem _ (mem_univ i)) (fun i => f (localRatio (colour A v) π i))]
  refine sum_le_sum fun C hc => ?_
  rw [fiber π A hc]
  refine (cvx_class A v ha (show C ∩ A ⊆ A from inter_subset_right) hf).trans_eq ?_
  refine sum_congr rfl fun i hi => congrArg f ?_
  obtain ⟨hi,ha⟩ := mem_inter.mp hi
  rw [localRatio,inside_class π hc hi]
  have he : blockOf (colour A v) i ∩ (C ∩ A) = blockOf (colour A v) i ∩ C := by
    ext j
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,(separates A v ha (mem_filter.mp h.1).2).1⟩⟩
  rw [localMass,localMass,he]

end Bulk.Ribbon

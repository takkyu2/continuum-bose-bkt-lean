module

public import Bulk.WireClosed

/-! # Entropy bound for the uniform law by minimizing a quadratic functional -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {V : Type*} {v : ι → V} {u w : Perm ι → ℝ} {σ : Perm ι} {P T : Finset ι}

lemma eligible_step (h : u ∈ eligible P T v σ) (ht : T ⊆ P) {a b : ι} (he : v a = v b) :
    half u (frame u (swap a b)) ∈ eligible P T v σ := by
  refine ⟨h.1.half (h.1.frame _),?_,h.2.2.step h.1 ht a b⟩
  intro π hπ i
  by_cases hp : u π = 0
  · have hh : u (swap a b * π) ≠ 0 := by
      intro hz
      simp [half,frame,hp,hz] at hπ
    exact (swap_label v _ _ he _).symm.trans (h.2.1 _ hh i)
  · exact h.2.1 _ hp i

def squareMass (w : Perm ι → ℝ) := ∑ π, w π ^ 2

lemma squareMass_frame (u : Perm ι → ℝ) (a b : ι) :
    squareMass (frame u (swap a b)) = squareMass u :=
  Equiv.sum_comp (Equiv.mulLeft (swap a b : Perm ι)) fun π => u π ^ 2

lemma half_unique (hh : squareMass u ≤ squareMass (half u w))
    (he : squareMass w = squareMass u) : w = u := by
  have hk (π : Perm ι) : (w π - u π)^2 = 2 * u π ^ 2 + 2 * w π ^ 2 -
      4 * half u w π ^ 2 := by unfold half; ring
  have h0 : ∑ π, (w π - u π)^2 = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [hk]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      ← Finset.mul_sum]
    unfold squareMass at hh he
    linarith
  ext π
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 π (Finset.mem_univ _)))

theorem UniformAt.entropy (hw : UniformAt v w) (hu : UnitLaw w) (hf : Fixed v w σ)
    (ht : T ⊆ P) : Entropy P T w := by
  obtain ⟨u,heu,hmin⟩ := (eligible_compact P T v σ).exists_isMinOn
    ⟨point σ,eligible_point P T v σ⟩ (f := squareMass) (by unfold squareMass; fun_prop)
  have hv : UniformAt v u := by
    intro a b h π
    exact congrFun (half_unique (hmin (eligible_step heu ht h)) (squareMass_frame u a b)) π
  have e := heu.1.unique hu hv hw heu.2.1 hf
  simpa [show frame u 1 = w by ext π; simp [frame,e]] using heu.2.2 1

end Bulk.Wire

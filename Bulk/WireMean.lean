module

public import Bulk.WireSwitch

/-! # Local invariance and the average of the adjugate -/

@[expose] public section
noncomputable section

open Equiv Matrix
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {V : Type*}

/-- Permutations can have any common law outside the vertices.
Swapping two outputs from the same vertex preserves their weight. -/
def UniformAt (v : ι → V) (w : Perm ι → ℝ) : Prop :=
  ∀ j k, v j = v k → ∀ π, w (Equiv.swap j k * π) = w π

/-- Orthogonality to every function constant on each group of outputs. -/
def Centered (v : ι → V) (x : ι → ℝ) : Prop :=
  ∀ g : ι → ℝ, (∀ j k, v j = v k → g j = g k) → ∑ i, g i * x i = 0

omit [DecidableEq ι] in
lemma center_of_sum [Fintype V] [DecidableEq V] {v : ι → V} {x : ι → ℝ}
    (h : ∀ a, ∑ i with v i = a, x i = 0) : Centered v x := by
  intro g hg
  rw [← Finset.sum_fiberwise Finset.univ v]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : ∃ i, v i = a
  · obtain ⟨j,rfl⟩ := ha
    refine (Finset.sum_congr rfl fun i hi =>
      congrArg (fun r : ℝ => r * x i) (hg i j (Finset.mem_filter.mp hi).2)).trans ?_
    rw [← Finset.mul_sum,h,mul_zero]
  · simp [Finset.filter_eq_empty_iff.mpr (show ∀ i ∈ Finset.univ, v i ≠ a from
          fun i _ e => ha ⟨i,e⟩)]

variable {v : ι → V} {w : Perm ι → ℝ} {x : ι → ℝ}

lemma UniformAt.kick_sum (hw : UniformAt v w) (P : Finset ι) (i : ι)
    {j k : ι} (h : v j = v k) :
    ∑ π, w π * (cut π P).cramer (follow π P *ᵥ kick j k) i = 0 := by
  let f (π : Perm ι) := w π * (cut π P).cramer (follow π P *ᵥ kick j k) i
  have he : ∑ π, f π = ∑ π, -f π := by
    rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap j k : Perm ι)) f]
    exact Finset.sum_congr rfl (fun π _ => by
      simp only [f,Equiv.coe_mulLeft,hw _ _ h π,cancel,Pi.neg_apply,mul_neg])
  rw [Finset.sum_neg_distrib] at he
  change ∑ π, f π = 0
  linarith

theorem UniformAt.mean (hw : UniformAt v w) (hx : Centered v x) (P : Finset ι) (i : ι) :
    ∑ π, w π * (cut π P).cramer x i = ∑ π, w π * (cut π P).det * x i := by
  let F (y : ι → ℝ) := ∑ π, w π * (cut π P).cramer (follow π P *ᵥ y) i
  let g (j : ι) := F (Pi.single j 1)
  have hg : ∀ j k, v j = v k → g j = g k := by
    intro j k h
    have he := hw.kick_sum P i h
    simpa only [kick,mulVec_sub,map_sub,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,
      sub_eq_zero,g,F] using he
  have hz : F x = 0 := by
    refine Eq.trans ?_ (hx g hg)
    unfold g F
    simp only [Finset.sum_mul,cramer_eq_adjugate_mulVec,mulVec_mulVec]
    rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [mulVec_single_one,col_apply]
    simp only [mulVec,dotProduct,Finset.mul_sum,mul_assoc]
  have h1 (π : Perm ι) :
      (cut π P).cramer x i - (cut π P).cramer (follow π P *ᵥ x) i = (cut π P).det * x i := by
    rw [← Pi.sub_apply,← map_sub]
    have he : x - follow π P *ᵥ x = cut π P *ᵥ x := by simp [cut,sub_mulVec]
    rw [he,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
    rfl
  simp_rw [mul_assoc (w _) (cut _ P).det,← h1,mul_sub]
  unfold F at hz
  rw [Finset.sum_sub_distrib,hz,sub_zero]

theorem UniformAt.score (hw : UniformAt v w) (hx : Centered v x) (P : Finset ι) :
    ∑ π, w π * (x ⬝ᵥ (cut π P).cramer x) =
      ∑ π, w π * (cut π P).det * ∑ i, x i ^ 2 := by
  simp only [dotProduct,Finset.mul_sum,pow_two]
  rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset (Perm ι)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm (w _) (x i),← mul_assoc (w _ * _) (x i), ← Finset.mul_sum,
    ← Finset.sum_mul,hw.mean hx P,mul_comm (x i),← Finset.sum_mul]

end Bulk.Wire

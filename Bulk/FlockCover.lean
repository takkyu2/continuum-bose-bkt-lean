module

public import Bulk.FlockLength

/-! # A double cover preserves the whole list of cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Wire Net Route Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m : ℕ} {V : Type*}
    {r : ℕ} [NeZero r] {π : Perm ι} {I : Fin r → ι}

omit [DecidableEq ι] in
lemma uncollapse {α β : Perm ι} {i j : ι ⊕ ι}
    (h : (β * π * α).SameCycle (project α i) (project α j)) :
    (doubled π α β).SameCycle i j := by
  let σ := doubled π α β
  have he (k) : σ.SameCycle (inr (project α k)) k := by
    cases k with
    | inr k => exact .rfl
    | inl k =>
      have h₁ : σ (inr (project α (inl k))) = inl k := by simp [σ,project]
      have h₂ : σ.SameCycle (inr (project α (inl k))) (σ (inr (project α (inl k)))) :=
        Perm.sameCycle_apply_right.mpr .rfl
      rwa [h₁] at h₂
  refine (he i).symm.trans (Perm.SameCycle.trans ?_ (he j))
  refine propagate h (p := fun t => σ.SameCycle (inr (project α i)) (inr t)) .rfl ?_
  intro k hk
  change σ.SameCycle _ (σ (σ (inr k)))
  rwa [Perm.sameCycle_apply_right,Perm.sameCycle_apply_right]

omit [DecidableEq ι] in
lemma lift_size (π α β : Perm ι) (i : ι ⊕ ι) :
    Net.count (doubled π α β) Finset.univ i ≤ 2 * Net.count (β * π * α) Finset.univ (project α i) := by
  let f := hit (β * π * α) (project α i)
  have h (k) : hit (doubled π α β) i k ≤ f (project α k) := by
    by_cases he : (doubled π α β).SameCycle i k
    · unfold hit f
      simp [hit,he,collapse he]
    · rw [hit,mark_false he];exact mark_nn _
  refine (Finset.sum_le_sum fun k _ => h k).trans ?_
  rw [Fintype.sum_sum_type]
  change (∑ k, f (α.symm k)) + (∑ k, f k) ≤ _
  rw [Equiv.sum_comp,← two_mul]
  exact le_rfl

lemma lift_rank (r : ℕ) [NeZero r] (G : Network (ι ⊕ ι) V b m) (π α β : Perm ι) :
    prize r G (doubled π α β) Finset.univ ≤ 2 * lengthAt r (β * π * α) := by
  let σ := doubled π α β
  let I := best r G σ Finset.univ
  let J := project α ∘ I
  let k := least (β * π * α) Finset.univ J
  refine (score_le σ Finset.univ I k).trans ?_
  rw [seats_alt]
  split
  next hi =>
    have hj : apart (β * π * α) J := fun i j h hh => hi i j h (uncollapse hh)
    have hh := score_bound (β * π * α) J
    rw [score,seats_alt,ite_eq_left hj] at hh
    exact (lift_size π α β (I k)).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  exact mul_nonneg (by norm_num) (length_nn _ _)

end Bulk.Flock

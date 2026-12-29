module

public import Bulk.FlockTurn

/-! # The return order at a finite list of outputs of a single vertex is uniform -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Wire Classical

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {π : Perm ι} {P : Finset ι} {x y z : ι} {d : J → ι} {σ : Perm J}

variable {V : Type*} {v : ι → V} {w : Perm ι → ℝ}

omit [Fintype ι] [DecidableEq J] in
lemma Reads.unique (h : Reads π d σ) {τ : Perm J} (h' : Reads π d τ)
    (hd : Function.Injective d) : σ = τ := by
  ext i
  have e := h' (τ.symm (σ i))
  rw [τ.apply_symm_apply] at e
  have hx := hd (origin (on_pin d _) (on_pin d _) (h i) e)
  exact (τ.symm_apply_eq.mp hx.symm)

omit [DecidableEq J] in
lemma turn_avg (hw : UniformAt v w) (hd : Function.Injective d)
    (he : ∀ i j, v (d i) = v (d j)) (τ : Perm J) (f : Perm ι → ℝ) :
    avg w (fun π => f (turn hd τ * π)) = avg w f := by
  refine Fintype.sum_bijective (Equiv.mulLeft (turn hd τ))
    (Equiv.mulLeft _).bijective _ _ fun π => ?_
  change w π * f (turn hd τ * π) = w (turn hd τ * π) * _
  rw [invariant hw hd he τ π]
  rfl

lemma ordered (hw : UniformAt v w) (hu : UnitLaw w) (hd : Function.Injective d)
    (he : ∀ i j, v (d i) = v (d j)) (σ τ : Perm J) :
    chance w (fun π => Reads π d σ) ≤ chance w (fun π => Reads π d τ) := by
  have hi (π : Perm ι) : Reads π d σ → Reads (turn hd (τ * σ⁻¹) * π) d τ := by
    intro h
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using h.turn hd (τ * σ⁻¹)
  unfold chance
  rw [← turn_avg hw hd he (τ * σ⁻¹) (fun π => mark (Reads π d τ))]
  exact Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (mark_imp (hi π)) (hu.nn π)

lemma uniform_reads (hw : UniformAt v w) (hu : UnitLaw w) (hd : Function.Injective d)
    (he : ∀ i j, v (d i) = v (d j)) (σ : Perm J) :
    chance w (fun π => Reads π d σ) = ((Fintype.card (Perm J):ℝ))⁻¹ := by
  have hs (π : Perm ι) : ∑ τ, mark (Reads π d τ) = 1 := by
    obtain ⟨τ,hτ⟩ := order_exists π hd
    rw [Finset.sum_eq_single_of_mem τ (Finset.mem_univ _)
      (fun a _ ha => mark_false (fun h => ha (Reads.unique h hτ hd))),mark_true hτ]
  have h (τ : Perm J) : chance w (fun π => Reads π d τ) = chance w (fun π => Reads π d σ) :=
    le_antisymm (ordered hw hu hd he τ σ) (ordered hw hu hd he σ τ)
  have ht : (∑ τ : Perm J, chance w (fun π => Reads π d τ)) = 1 := by
    unfold chance
    rw [← avg_sum w Finset.univ (fun τ π => mark (Reads π d τ))]
    simp only [hs,hu.const]
  rw [Finset.sum_congr rfl (fun τ _ => h τ),Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ] at ht
  exact eq_inv_of_mul_eq_one_right ht

end Bulk.Flock

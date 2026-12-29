module

public import Gas.Physical

/-! # Reality of the twisted canonical trace by reversal of the lifts -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ComplexConjugate ENNReal Nat

namespace BoseGas2D.Gas.Disk

open Cut Limit

variable {ρ L t T : ℝ} {n : ℕ}

theorem move_reverse (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t) (g : Move n) (X : Fin n → Plane) :
    planeKernel (disk ρ) L t X (move L g⁻¹ X) = planeKernel (disk ρ) L t X (move L g X) := by
  have hi := (lifted_invariant hρ L ht).inv g⁻¹ X (move L g X)
  rw [← move_mul, inv_mul_cancel, move_one, lifted, lifted, plane_symm hρ L ht] at hi
  have hk := isDominated_planeKernel (ι := Fin n) (measurable_disk ρ) L ht
  exact (ENNReal.ofReal_eq_ofReal_iff (hk.nonneg _ _) (hk.nonneg _ _)).mp hi

def reverseLift (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n → Fin 2 → ℤ) where
  toFun u i := -u (π⁻¹ i)
  invFun u i := -u (π i)
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp

def wTrace (ρ L t : ℝ) (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ) : ℝ :=
  shiftTrace (cellVol L n) (fun X => X) (fun X => X ∘ π) L (planeKernel (disk ρ) L t) u

theorem wTrace_reverse (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t) (π : Equiv.Perm (Fin n))
    (u : Fin n → Fin 2 → ℤ) :
    wTrace ρ L t π⁻¹ (reverseLift π u) = wTrace ρ L t π u := by
  unfold wTrace shiftTrace
  exact integral_congr_ae (.of_forall fun X => move_reverse hρ L ht ⟨π, u⟩ X)

theorem sum_reverse (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ) :
    (∑ i, (reverseLift π u i 0 : ℝ)) = -∑ i, (u i 0 : ℝ) := by
  simp only [reverseLift, Equiv.coe_fn_mk, Pi.neg_apply, Int.cast_neg, Finset.sum_neg_distrib]
  rw [Equiv.sum_comp π⁻¹ fun i => (u i 0 : ℝ)]

theorem real_partition (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (θ : ℝ) :
    (partitionFunction (disk ρ) L T n θ).im = 0 := by
  let f (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ) :=
    Complex.exp (Complex.I * (-(θ * ∑ i, (u i 0 : ℝ)) : ℝ)) * (wTrace ρ L (1 / T) π u : ℂ)
  have hr : ∀ π u, conj (f π⁻¹ (reverseLift π u)) = f π u := by
    intro π u
    unfold f
    rw [wTrace_reverse hρ L (one_div_pos.mpr hT), sum_reverse, map_mul,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    simp
  rw [← Complex.conj_eq_iff_im, partitionFunction_eq (measurable_disk ρ) hL hT, map_mul,
    Complex.conj_ofReal, map_sum]
  refine congrArg (_ * ·) ?_
  change ∑ π, conj (∑' u, f π u) = ∑ π, ∑' u, f π u
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) fun π => conj (∑' u, f π u)]
  refine Finset.sum_congr rfl fun π _ => ?_
  change conj (∑' u, f π⁻¹ u) = ∑' u, f π u
  rw [Complex.conj_tsum, ← (reverseLift π).tsum_eq fun u => conj (f π⁻¹ u)]
  exact tsum_congr (hr π)

end BoseGas2D.Gas.Disk

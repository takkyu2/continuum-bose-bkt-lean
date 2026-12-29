module

public import Bulk.TwistAngles

/-! # Reality of the twisted canonical trace by reversal of the lifts -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ComplexConjugate ENNReal Nat

namespace Bulk.Vector

open Cut Limit Kernel

variable {v : Space → ℝ≥0∞} {L t T : ℝ} {n : ℕ}

theorem move_reverse (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (g : Move n) (X : Fin n → Space) :
    planeKernel v L t X (move L g⁻¹ X) = planeKernel v L t X (move L g X) := by
  have hi := (lifted_invariant hv hL ht).inv g⁻¹ X (move L g X)
  rw [← move_mul, inv_mul_cancel, move_one, lifted, lifted, plane_symm hv hL ht] at hi
  have hk := isDominated_planeKernel (ι := Fin n) hv.measurable L ht
  exact (ENNReal.ofReal_eq_ofReal_iff (hk.nonneg _ _) (hk.nonneg _ _)).mp hi

def reverseLift (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n → Fin 3 → ℤ) where
  toFun u i := -u (π⁻¹ i)
  invFun u i := -u (π i)
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp

theorem wTrace_reverse (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (π : Equiv.Perm (Fin n))
    (u : Fin n → Fin 3 → ℤ) :
    wTrace v L t π⁻¹ (reverseLift π u) = wTrace v L t π u := by
  unfold wTrace shiftTrace
  exact integral_congr_ae (.of_forall fun X => move_reverse hv hL ht ⟨π, u⟩ X)

theorem sum_reverse (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) (z : Space) :
    projected z (reverseLift π u) = -projected z u := by
  unfold projected
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [reverseLift, Equiv.coe_fn_mk, Pi.neg_apply, Int.cast_neg, Finset.sum_neg_distrib]
  rw [Equiv.sum_comp π⁻¹ fun i => (u i k : ℝ),mul_neg]

theorem real (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space) (θ : ℝ) :
    (twistedZ v L T n z θ).im = 0 := by
  let f (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) :=
    Complex.exp (Complex.I * (-(θ * projected z u) : ℝ)) * (wTrace v L (1 / T) π u : ℂ)
  have hr : ∀ π u, conj (f π⁻¹ (reverseLift π u)) = f π u := by
    intro π u
    unfold f
    rw [wTrace_reverse hv hL (one_div_pos.mpr hT), sum_reverse, map_mul,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    simp
  rw [← Complex.conj_eq_iff_im, twist_eq, map_mul,
    Complex.conj_ofReal, map_sum]
  refine congrArg (_ * ·) ?_
  change ∑ π, conj (∑' u, f π u) = ∑ π, ∑' u, f π u
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) fun π => conj (∑' u, f π u)]
  refine Finset.sum_congr rfl fun π _ => ?_
  change conj (∑' u, f π⁻¹ u) = ∑' u, f π u
  rw [Complex.conj_tsum, ← (reverseLift π).tsum_eq fun u => conj (f π⁻¹ u)]
  exact tsum_congr (hr π)

end Bulk.Vector

module

public import Bulk.Physical
public import Bulk.TwistModel

/-! # The characteristic function of the total winding -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Nat ComplexConjugate

namespace Bulk.Vector
open Limit


def wTrace {n : ℕ} (v : Space → ℝ≥0∞) (L t : ℝ) (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) : ℝ :=
  shiftTrace (cellVol L n) (fun X => X) (fun X => X ∘ π) L (planeKernel v L t) u

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

theorem pos (hv : Measurable v) (L : ℝ) (hT : 0 < T) (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) :
    0 ≤ wTrace v L (1/T) π u :=
  shiftTrace_nonneg (isDominated_planeKernel hv L (one_div_pos.mpr hT)) _

theorem twist_eq (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (z : Space) (θ : ℝ) :
    twistedZ v L T n z θ =
      (((n ! : ℕ) : ℝ)⁻¹ : ℝ) * ∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 3 → ℤ,
        Complex.exp (Complex.I * (-(θ * projected z u) : ℝ)) *
          (wTrace v L (1/T) π u : ℂ) := by
  unfold twistedZ
  push_cast
  rfl

theorem e₁ (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (θ : ℝ) :
    twistedZ v L T n (WithLp.toLp 2 ![1,0,0]) θ = partitionFunction v L T n θ := by
  rw [partitionFunction_eq hv hL hT, twist_eq]
  simp [projected, Fin.sum_univ_three,wTrace]

theorem series (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space) (θ : ℝ) :
    (twistedZ v L T n z θ).re = (n ! : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∑' u,
      wTrace v L (1/T) π u * Real.cos (θ * projected z u) := by
  have := isFiniteMeasure_cellVol hL n
  have ht := one_div_pos.mpr hT
  have hK := isDominated_planeKernel (ι := Fin n) hv L ht
  rw [twist_eq, Complex.re_ofReal_mul, Complex.re_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => ?_)
  have hs : Summable fun u => Complex.exp (Complex.I * (-(θ * projected z u) : ℝ)) *
      (wTrace v L (1/T) π u : ℂ) := by
    refine Summable.of_norm (((isFrame_closed hL n π).summable_shiftTrace hK hL ht).congr
      fun u => ?_)
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (pos hv L hT π u)]
    rfl
  rw [Complex.re_tsum hs]
  refine tsum_congr fun u => ?_
  rw [Complex.re_mul_ofReal, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm]

theorem zero (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space) :
    twistedZ v L T n z 0 = partitionFunction v L T n 0 := by
  rw [← e₁ hv hL hT, twist_eq, twist_eq]
  simp

end Bulk.Vector

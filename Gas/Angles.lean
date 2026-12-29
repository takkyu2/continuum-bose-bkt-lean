module

public import Gas.Turn
import BoseGas2D.Gas.GasLimitDeriv

/-!
# The response to a vector twist

A quarter-turn orbit gives the full isotropic second moment without
differentiating any of the summands of the Dyson expansion.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Nat ComplexConjugate

namespace BoseGas2D.Gas

/-- Canonical partition function at total twist vector θ z, by summing over lifts. -/
def twistedZ (ρ L T : ℝ) (n : ℕ) (z : Plane) (θ : ℝ) : ℂ :=
  (n ! : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 2 → ℤ,
    Complex.exp (Complex.I * (-(θ * projected z u) : ℝ)) *
      (liftTrace ρ L T π u : ℂ)

namespace Disk.Turn

open Limit

variable {ρ L T : ℝ} {n : ℕ}

abbrev xsum (u : Fin n → Fin 2 → ℤ) : ℝ := ∑ i, (u i 0 : ℝ)

theorem sq_pair (z : Plane) (u : Fin n → Fin 2 → ℤ) :
    projected z u ^ 2 + projected z (lifts n u) ^ 2 =
      ‖z‖ ^ 2 * (xsum u ^ 2 + xsum (lifts n u) ^ 2) := by
  have h : ∀ i, lifts n u i = ![-u i 1, u i 0] := fun i => rfl
  simp only [projected, xsum, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h,
    Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg,
    Finset.sum_neg_distrib]
  ring

theorem pos (ρ L : ℝ) (hT : 0 < T) (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ) :
    0 ≤ wTrace ρ L (1/T) π u :=
  shiftTrace_nonneg (isDominated_planeKernel (measurable_disk ρ) L (one_div_pos.mpr hT)) _

theorem mom_x (ρ : ℝ) (hL : 0 < L) (hT : 0 < T) (π : Equiv.Perm (Fin n)) :
    Summable fun u => wTrace ρ L (1/T) π u * xsum u ^ 2 := by
  have := isFiniteMeasure_cellVol hL n
  have ht := one_div_pos.mpr hT
  have hK := isDominated_planeKernel (ι := Fin n) (measurable_disk ρ) L ht
  have h := (isFrame_closed hL n π).summable_moments hK hL ht
  exact Summable.of_nonneg_of_le (fun u => mul_nonneg (pos ρ L hT π u) (sq_nonneg _))
    (fun u => mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (pos ρ L hT π u)) h

theorem mom_z (ρ : ℝ) (hL : 0 < L) (hT : 0 < T) (π : Equiv.Perm (Fin n)) (z : Plane) :
    Summable fun u => wTrace ρ L (1/T) π u * projected z u ^ 2 := by
  have hx := mom_x ρ hL hT π
  have hy := hx.comp_injective (lifts n).injective
  refine Summable.of_nonneg_of_le (fun u => mul_nonneg (pos ρ L hT π u) (sq_nonneg _))
    (fun u => ?_) ((hx.add hy).mul_left (‖z‖ ^ 2))
  simp only [Function.comp_apply, weight]
  rw [← mul_add, mul_left_comm, ← sq_pair]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (pos ρ L hT π u)

theorem mean_square (ρ : ℝ) (hL : 0 < L) (hT : 0 < T) (π : Equiv.Perm (Fin n)) (z : Plane) :
    ∑' u, wTrace ρ L (1/T) π u * projected z u ^ 2 =
      ‖z‖ ^ 2 * ∑' u, wTrace ρ L (1/T) π u * xsum u ^ 2 := by
  let f := fun u => wTrace ρ L (1/T) π u * projected z u ^ 2
  let g := fun u => wTrace ρ L (1/T) π u * xsum u ^ 2
  have hf : Summable f := mom_z ρ hL hT π z
  have hg : Summable g := mom_x ρ hL hT π
  have h : ∑' u, (f u + f (lifts n u)) = ‖z‖ ^ 2 * ∑' u, (g u + g (lifts n u)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun u => ?_
    unfold f g
    rw [weight, ← mul_add, ← mul_add, sq_pair, mul_left_comm]
  have hf' : Summable (fun u => f (lifts n u)) := hf.comp_injective (lifts n).injective
  have hg' : Summable (fun u => g (lifts n u)) := hg.comp_injective (lifts n).injective
  rw [hf.tsum_add hf', hg.tsum_add hg',
    (lifts n).tsum_eq f, (lifts n).tsum_eq g, mul_add] at h
  change ∑' u, f u = ‖z‖ ^ 2 * ∑' u, g u
  linarith

theorem twist_eq (ρ L T : ℝ) (n : ℕ) (z : Plane) (θ : ℝ) :
    twistedZ ρ L T n z θ =
      (((n ! : ℕ) : ℝ)⁻¹ : ℝ) * ∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 2 → ℤ,
        Complex.exp (Complex.I * (-(θ * projected z u) : ℝ)) *
          (wTrace ρ L (1/T) π u : ℂ) := by
  unfold twistedZ
  push_cast
  rfl

theorem e₁ (ρ : ℝ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (θ : ℝ) :
    twistedZ ρ L T n (WithLp.toLp 2 ![1,0]) θ = partitionFunction (disk ρ) L T n θ := by
  rw [partitionFunction_eq (measurable_disk ρ) hL hT, twist_eq]
  simp only [projected, Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, zero_mul, add_zero]
  rfl

theorem series (ρ : ℝ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Plane) (θ : ℝ) :
    (twistedZ ρ L T n z θ).re = (n ! : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∑' u,
      wTrace ρ L (1/T) π u * Real.cos (θ * projected z u) := by
  have := isFiniteMeasure_cellVol hL n
  have ht := one_div_pos.mpr hT
  have hK := isDominated_planeKernel (ι := Fin n) (measurable_disk ρ) L ht
  rw [twist_eq, Complex.re_ofReal_mul, Complex.re_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => ?_)
  have hs : Summable fun u => Complex.exp (Complex.I * (-(θ * projected z u) : ℝ)) *
      (wTrace ρ L (1/T) π u : ℂ) := by
    refine Summable.of_norm (((isFrame_closed hL n π).summable_shiftTrace hK hL ht).congr
      fun u => ?_)
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (pos ρ L hT π u)]
    rfl
  rw [Complex.re_tsum hs]
  refine tsum_congr fun u => ?_
  rw [Complex.re_mul_ofReal, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm]

theorem real (ρ L T : ℝ) (n : ℕ) (z : Plane) (θ : ℝ) :
    (twistedZ ρ L T n z θ).im = 0 := by
  rw [← Complex.conj_eq_iff_im, twist_eq, map_mul, Complex.conj_ofReal, map_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => ?_)
  rw [Complex.conj_tsum, ← (lifts n).tsum_eq, ← (lifts n).tsum_eq (fun u => conj _)]
  refine tsum_congr fun u => ?_
  have hp : projected z (lifts n (lifts n u)) = -projected z u := by
    have h : ∀ i k, lifts n (lifts n u) i k = -u i k := by
      intro i k
      fin_cases k <;> simp [lifts, turnZ]
    simp [projected, h, Finset.sum_neg_distrib]
  rw [weight, weight, hp, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal]
  simp

theorem zero (ρ : ℝ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Plane) :
    twistedZ ρ L T n z 0 = partitionFunction (disk ρ) L T n 0 := by
  rw [← e₁ ρ hL hT, twist_eq, twist_eq]
  simp

theorem curvature (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Plane) :
    L ^ 2 / (2 * n) * iteratedDeriv 2 (fun θ => -T * Real.log (twistedZ ρ L T n z θ).re) 0 =
      ‖z‖ ^ 2 * superfluidFraction (disk ρ) L T n := by
  have := isFiniteMeasure_cellVol hL n
  have ht := one_div_pos.mpr hT
  have hK := isDominated_planeKernel (ι := Fin n) (measurable_disk ρ) L ht
  have hs (π : Equiv.Perm (Fin n)) :
      Summable fun u => wTrace ρ L (1/T) π u * (1 + projected z u ^ 2) := by
    have h0 : Summable (wTrace ρ L (1/T) π) := (isFrame_closed hL n π).summable_shiftTrace hK hL ht
    simpa only [mul_add, mul_one] using h0.add (mom_z ρ hL hT π z)
  have h1 : ∀ θ, HasDerivAt (fun θ => (twistedZ ρ L T n z θ).re) _ θ := fun θ => by
    simp_rw [series ρ hL hT]
    exact (HasDerivAt.fun_sum fun π _ =>
      hasDerivAt_cosSeries (w := projected z) (pos ρ L hT π) (hs π) θ).const_mul _
  have h2 := (HasDerivAt.fun_sum (u := Finset.univ) fun (π : Equiv.Perm (Fin n)) _ =>
    hasDerivAt_sinSeries (w := projected z) (pos ρ L hT π) (hs π) 0).const_mul (n ! : ℝ)⁻¹
  have h := iteratedDeriv_two_log (T := T) h1 h2 (by simp)
    (by rw [zero ρ hL hT]; exact partition_pos hρ hL hT n)
  have hsecond : (n ! : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∑' u,
      -(wTrace ρ L (1/T) π u * projected z u ^ 2 * Real.cos (0 * projected z u)) =
      -(‖z‖ ^ 2 * closedSum L n (fun u => xsum u ^ 2) (planeKernel (disk ρ) L (1/T))) := by
    simp only [zero_mul, Real.cos_zero, mul_one, tsum_neg, Finset.sum_neg_distrib, mul_neg,
      mean_square ρ hL hT, ← Finset.mul_sum]
    unfold closedSum shiftSum
    rw [mul_left_comm]
    congr 3
    exact Finset.sum_congr rfl fun π _ => tsum_congr fun u => mul_comm _ _
  rw [h, hsecond, zero ρ hL hT, partitionFunction_zero (measurable_disk ρ) hL hT,
    Complex.ofReal_re, superfluidFraction_eq (measurable_disk ρ) hL hT n (closed_pos hρ hL hT n)]
  unfold xsum
  ring

end Disk.Turn

theorem Disk.vector_twist {ρ L T : ℝ} (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    (∀ θ, twistedZ ρ L T n (WithLp.toLp 2 ![1,0]) θ = partitionFunction (disk ρ) L T n θ) ∧
    ∀ z : Plane, (∀ θ, (twistedZ ρ L T n z θ).im = 0) ∧
      L ^ 2 / (2 * n) * iteratedDeriv 2 (fun θ => -T * Real.log (twistedZ ρ L T n z θ).re) 0 =
        ‖z‖ ^ 2 * superfluidFraction (disk ρ) L T n := by
  exact ⟨Disk.Turn.e₁ ρ hL hT n, fun z =>
    ⟨Disk.Turn.real ρ L T n z, Disk.Turn.curvature hρ hL hT n z⟩⟩

end BoseGas2D.Gas

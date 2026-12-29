module

public import Gas.Positive

/-!
# Real tilts and imaginary twists

Positive definiteness of a compensated Laplace transform gives a
sharp lower bound on the characteristic function.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoseGas2D.Gas.Analytic
variable {ι : Type} {w X : ι → ℝ}

def laplace (w X : ι → ℝ) (z : ℂ) : ℂ :=
  ∑' i, (w i : ℂ) * Complex.exp (z * (X i : ℂ))

theorem entire (hw : ∀ i, 0 ≤ w i) (hb : ∀ r : ℝ, Summable fun i => w i * Real.exp (r * X i)) :
    Differentiable ℂ (laplace w X) := by
  intro z
  let R := ‖z‖ + 1
  have hz : z ∈ Metric.ball (0 : ℂ) R := by simp [Metric.mem_ball, R]
  let F (i : ι) (z : ℂ) := (w i : ℂ) * Complex.exp (z * (X i : ℂ))
  have hF : ∀ i, DifferentiableOn ℂ (F i) (Metric.ball 0 R) := by
    intro i; unfold F; fun_prop
  refine DifferentiableOn.differentiableAt
    (Complex.differentiableOn_tsum_of_summable_norm ((hb R).add (hb (-R))) hF
      Metric.isOpen_ball ?_) (Metric.isOpen_ball.mem_nhds hz)
  intro i y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i),
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rcases le_total 0 (X i) with h | h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ((Complex.re_le_norm y).trans hy.le) h)) (hw i))
      (mul_nonneg (hw i) (Real.exp_pos _).le)
  · have hle : -R ≤ y.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm y)).1]
    exact le_add_of_nonneg_of_le (mul_nonneg (hw i) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hle h)) (hw i))

theorem on_line (w X : ι → ℝ) (s : ℝ) :
    laplace w X s = ((∑' i, w i * Real.exp (s * X i) : ℝ) : ℂ) := by
  rw [laplace, Complex.ofReal_tsum]
  exact tsum_congr fun i => by simp

theorem on_imaginary (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (X : ι → ℝ) (s : ℝ) :
    (laplace w X (s * Complex.I)).re = ∑' i, w i * Real.cos (s * X i) := by
  have ht : Summable (fun i => (w i : ℂ) * Complex.exp (s * Complex.I * X i)) := by
    refine Summable.of_norm (hs.congr fun i => ?_)
    rw [mul_right_comm, ← Complex.ofReal_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (hw i)]
  rw [laplace, Complex.re_tsum ht]
  exact tsum_congr fun i => by
    rw [mul_right_comm (s : ℂ), ← Complex.ofReal_mul, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]

theorem gaussian (hw : ∀ i, 0 ≤ w i) (hb : ∀ r : ℝ, Summable fun i => w i * Real.exp (r * X i))
    {A : ℝ} (hp : Positive fun r => Real.exp (-A * r ^ 2) * ∑' i, w i * Real.exp (r * X i))
    (s : ℝ) : Real.exp (-A * s ^ 2) * ∑' i, w i ≤ ∑' i, w i * Real.cos (s * X i) := by
  let f (z : ℂ) := Complex.exp (-A * z ^ 2) * laplace w X z
  have hf : Differentiable ℂ f := by
    have := entire hw hb
    unfold f
    exact Differentiable.mul (by fun_prop) this
  have hp' : Positive (fun r => (f r).re) := by
    have he (r : ℝ) : (f r).re = Real.exp (-A * r ^ 2) * ∑' i, w i * Real.exp (r * X i) := by
      unfold f
      rw [on_line, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [he]
    intro _ _ a x
    exact hp a x
  have hs : Summable w := by simpa using hb 0
  have he (r : ℝ) : (f (r * Complex.I)).re =
      Real.exp (A * r ^ 2) * ∑' i, w i * Real.cos (r * X i) := by
    unfold f
    rw [show (-(A : ℂ) * ((r : ℂ) * Complex.I) ^ 2) = ((A * r ^ 2 : ℝ) : ℂ) by
      rw [mul_pow, Complex.I_sq]; push_cast; ring,
      ← Complex.ofReal_exp, Complex.re_ofReal_mul, on_imaginary hw hs]
  have h := imaginary hf hp' s
  have h0 : (f 0).re = ∑' i, w i := by simpa using he 0
  rw [h0, he, ← neg_mul, ← Complex.ofReal_neg, he, neg_sq] at h
  simp only [neg_mul, Real.cos_neg] at h
  rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

end BoseGas2D.Gas.Analytic

module

public import Gas.Gaussian

/-! # Comparing three compensated cosine transforms by positivity on the real axis -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoseGas2D.Gas.Analytic

variable {ι : Type}

structure Tilt (ι : Type) where
  w : ι → ℝ
  X : ι → ℝ
  pos : ∀ i, 0 ≤ w i
  summable : ∀ r : ℝ, Summable fun i => w i * Real.exp (r * X i)

namespace Tilt

def ext (a : Tilt ι) (A : ℝ) (z : ℂ) := Complex.exp (-A * z^2) * laplace a.w a.X z
def ray (a : Tilt ι) (A s : ℝ) := Real.exp (-A * s^2) * ∑' i, a.w i * Real.exp (s * a.X i)
def cos (a : Tilt ι) := ∑' i, a.w i * Real.cos (a.X i)

lemma entire_ext (a : Tilt ι) (A : ℝ) : Differentiable ℂ (a.ext A) :=
  Differentiable.mul (by fun_prop) (entire a.pos a.summable)

lemma real_ext (a : Tilt ι) (A r : ℝ) : (a.ext A r).re = a.ray A r := by
  rw [ext,on_line, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

lemma imag_ext (a : Tilt ι) (A : ℝ) (s : ℝ) :
    (a.ext A (s * Complex.I)).re = Real.exp (A*s^2) * ∑' i, a.w i * Real.cos (s*a.X i) := by
  have hs : Summable a.w := by simpa using a.summable 0
  rw [ext, show (-(A : ℂ) * ((s : ℂ) * Complex.I) ^ 2) = ((A * s ^ 2 : ℝ) : ℂ) by
    rw [mul_pow, Complex.I_sq]; push_cast; ring,
    ← Complex.ofReal_exp, Complex.re_ofReal_mul, on_imaginary a.pos hs]

lemma imag_unit (a : Tilt ι) (A : ℝ) :
    (a.ext A Complex.I).re = Real.exp A * a.cos := by
  simpa [cos] using a.imag_ext A 1

lemma imag_neg (a : Tilt ι) (A : ℝ) :
    (a.ext A (-Complex.I)).re = Real.exp A * a.cos := by
  simpa [cos] using a.imag_ext A (-1)

theorem compare_cos (a b c : Tilt ι) (A : ℝ)
    (hp : Positive fun r => 2*a.ray A r - b.ray A r - c.ray A r) :
    b.cos + c.cos ≤ 2 * a.cos := by
  let F (z : ℂ) := 2*a.ext A z - b.ext A z - c.ext A z
  have hf : Differentiable ℂ F :=
    ((differentiable_const _).mul (a.entire_ext A) |>.sub (b.entire_ext A)).sub (c.entire_ext A)
  have he (z : ℂ) : (F z).re = 2*(a.ext A z).re - (b.ext A z).re - (c.ext A z).re := by
    simp [F,Complex.mul_re]
  have hp' : Positive (fun r => (F r).re) := by
    simp_rw [he,real_ext]
    exact hp
  have h0 := hp'.at_zero
  rw [Complex.ofReal_zero] at h0
  have h := imaginary hf hp' 1
  rw [Complex.ofReal_one,one_mul,he Complex.I,he (-Complex.I),
    imag_unit,imag_unit,imag_unit,imag_neg,imag_neg,imag_neg] at h
  exact (mul_le_mul_iff_right₀ (Real.exp_pos A)).mp (by linarith)

end Tilt
end BoseGas2D.Gas.Analytic

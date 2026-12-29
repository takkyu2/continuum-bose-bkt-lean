module

public import Gas.Spatial
public import Gas.Schur

/-! # Exact variational maximum of single-particle occupation -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace BoseGas2D.Gas

namespace Disk
open LoopBounds

variable {ρ L T : ℝ} {n : ℕ}

theorem row_complex (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x y : Plane) :
    densityMatrix (disk ρ) L T n x y = (row ρ L T n x y : ℂ) := by
  apply Complex.ext <;> simp [row, (density_bounds hρ hL hT n x y).1]

theorem occupation_le (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ)
    {ψ : Plane → ℂ} (hm : Measurable ψ) (hψ : ∫⁻ x in cell L, ENNReal.ofReal (‖ψ x‖ ^ 2) = 1) :
    ‖occupation ρ L T n ψ‖ ≤ spatialMoment ρ L T n 0 := by
  let p (x y : Plane) := ENNReal.ofReal (row ρ L T n x y)
  have hp : Measurable (Function.uncurry p) := (row_measurable hρ hL hT n).ennreal_ofReal
  have hs : ∀ x y, p x y = p y x := fun x y => congrArg ENNReal.ofReal (row_symmetric hρ hL hT n x y)
  unfold occupation
  refine norm_double _ (moment_nonneg hρ hL hT n 0)
    (schur_weight (γ := densityMatrix (disk ρ) L T n) hp hs (fun x => (row_lintegral hρ hL hT n x).le) hm hψ ?_)
  intro x y
  rw [row_complex hρ hL hT, Complex.norm_real, Real.norm_of_nonneg (row_nonneg hρ hL hT n x y)]

theorem constant_normalized (hL : 0 < L) :
    (∫⁻ _x in cell L, ENNReal.ofReal (‖((1/L:ℝ) : ℂ)‖ ^ 2)) = 1 := by
  rw [setLIntegral_const, volume_cell hL, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  field_simp
  simp

theorem constant_occupation (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    occupation ρ L T n (fun _ => ((1/L:ℝ) : ℂ)) = (spatialMoment ρ L T n 0 : ℂ) := by
  have hk (x : Plane) : (∫ y in cell L, densityMatrix (disk ρ) L T n x y) =
      (spatialMoment ρ L T n 0 : ℂ) := by
    simp only [row_complex hρ hL hT, integral_complex_ofReal, row_integral hρ hL hT]
  simp only [occupation, Complex.conj_ofReal, integral_mul_const, integral_const_mul, hk]
  rw [setIntegral_const, Measure.real, volume_cell hL,
    ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]
  push_cast
  have h : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp

theorem maximal_occupation (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    (∫⁻ _x in cell L, ENNReal.ofReal (‖((1/L:ℝ) : ℂ)‖ ^ 2)) = 1 ∧
    occupation ρ L T n (fun _ => ((1/L:ℝ) : ℂ)) = (spatialMoment ρ L T n 0 : ℂ) ∧
    ∀ ψ : Plane → ℂ, Measurable ψ → (∫⁻ x in cell L, ENNReal.ofReal (‖ψ x‖ ^ 2)) = 1 →
      ‖occupation ρ L T n ψ‖ ≤ spatialMoment ρ L T n 0 :=
  ⟨constant_normalized hL, constant_occupation hρ hL hT n, fun _ => occupation_le hρ hL hT n⟩

end Disk
end BoseGas2D.Gas

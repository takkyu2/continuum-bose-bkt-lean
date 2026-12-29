module

public import Bulk.Spatial
public import Gas.Schur

/-! # Exact variational maximum of single-particle occupation -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace Bulk.Kernel
open LoopBounds Unfold

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

theorem row_complex (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x y : Space) :
    densityMatrix v L T n x y = (row v L T n x y : ℂ) := by
  apply Complex.ext <;> simp [row, (density_bounds hv hL hT n x y).1]

theorem occupation_le (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ)
    {ψ : Space → ℂ} (hm : Measurable ψ) (hψ : ∫⁻ x in cell L, ENNReal.ofReal (‖ψ x‖ ^ 2) = 1) :
    ‖occupation v L T n ψ‖ ≤ spatialMoment v L T n 0 := by
  let p (x y : Space) := ENNReal.ofReal (row v L T n x y)
  have hp : Measurable (Function.uncurry p) := (row_measurable hv hL hT n).ennreal_ofReal
  have hs : ∀ x y, p x y = p y x := fun x y => congrArg ENNReal.ofReal (row_symmetric hv hL hT n x y)
  unfold occupation
  refine BoseGas2D.Gas.norm_double _ (moment_nonneg hv hL hT n 0)
    (BoseGas2D.Gas.schur_weight (γ := densityMatrix v L T n) hp hs (fun x => (row_lintegral hv hL hT n x).le) hm hψ ?_)
  intro x y
  rw [row_complex hv hL hT, Complex.norm_real, Real.norm_of_nonneg (row_nonneg hv hL hT n x y)]

theorem constant_normalized (hL : 0 < L) :
    (∫⁻ _x in cell L, ENNReal.ofReal (‖((1/√(L^3):ℝ) : ℂ)‖ ^ 2)) = 1 := by
  rw [setLIntegral_const, volume_cell hL, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  simp

theorem constant_occupation (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    occupation v L T n (fun _ => ((1/√(L^3):ℝ) : ℂ)) = (spatialMoment v L T n 0 : ℂ) := by
  have hk (x : Space) : (∫ y in cell L, densityMatrix v L T n x y) =
      (spatialMoment v L T n 0 : ℂ) := by
    simp only [row_complex hv hL hT, integral_complex_ofReal, row_integral hv hL hT]
  simp only [occupation, Complex.conj_ofReal, integral_mul_const, integral_const_mul, hk]
  rw [setIntegral_const, Measure.real, volume_cell hL,
    ENNReal.toReal_ofReal (pow_nonneg hL.le _), Complex.real_smul]
  have e : L ^ 3 * (1/√(L^3)) * spatialMoment v L T n 0 * (1/√(L^3)) =
      spatialMoment v L T n 0 := by
    have hl : 0 < √(L^3) := by positivity
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  exact_mod_cast e

theorem maximal_occupation (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    (∫⁻ _x in cell L, ENNReal.ofReal (‖((1/√(L^3):ℝ) : ℂ)‖ ^ 2)) = 1 ∧
    occupation v L T n (fun _ => ((1/√(L^3):ℝ) : ℂ)) = (spatialMoment v L T n 0 : ℂ) ∧
    ∀ ψ : Space → ℂ, Measurable ψ → (∫⁻ x in cell L, ENNReal.ofReal (‖ψ x‖ ^ 2)) = 1 →
      ‖occupation v L T n ψ‖ ≤ spatialMoment v L T n 0 :=
  ⟨constant_normalized hL, constant_occupation hv hL hT n, fun _ => occupation_le hv hL hT n⟩

end Bulk.Kernel

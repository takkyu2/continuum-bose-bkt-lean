module

public import Gas.Reduced
import BoseGas2D.Gas.LimitLower

/-! # Finite-volume normalization and pointwise bound of the one-body kernel -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Disk

open Limit

variable {ρ L t T : ℝ} {n : ℕ}

theorem closed_pos (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    0 < closedSum L n (fun _ => 1) (planeKernel (disk ρ) L (1 / T)) := by
  have h := partition_pos hρ hL hT n
  rwa [partitionFunction_zero (measurable_disk ρ) hL hT, Complex.ofReal_re] at h

theorem reduced_real (hL : 0 < L) (ht : 0 < t) (ρ : ℝ) (n : ℕ) (x y : Plane) :
    (reduced ρ L t n x y).toReal =
      (n ! : ℝ) * openSum L n x y (planeKernel (disk ρ) L t) := by
  rw [reduced_eq hL ht, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (openSum_nonneg (isDominated_planeKernel (measurable_disk ρ) L ht))]

theorem density_diag (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x : Plane) :
    (densityMatrix (disk ρ) L T n x x).re = (n + 1 : ℝ) / L ^ 2 := by
  have ht : 0 < 1 / T := one_div_pos.mpr hT
  have hp := closed_pos hρ hL hT (n + 1)
  have h := congrArg ENNReal.toReal (reduced_diagonal hρ hL ht n x)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), reduced_real hL ht,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hp.le, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  rw [densityMatrix_eq (measurable_disk ρ) hL hT, Complex.ofReal_re, div_eq_div_iff hp.ne'
    (by positivity)]
  apply mul_left_cancel₀ (show (n ! : ℝ) ≠ 0 by exact_mod_cast n.factorial_ne_zero)
  linarith

theorem density_bounds (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x y : Plane) :
    (densityMatrix (disk ρ) L T n x y).im = 0 ∧
    0 ≤ (densityMatrix (disk ρ) L T n x y).re ∧
    (densityMatrix (disk ρ) L T n x y).re ≤ (n + 1 : ℝ) / L ^ 2 := by
  have ht : 0 < 1 / T := one_div_pos.mpr hT
  have hp := closed_pos hρ hL hT (n + 1)
  have hfin : reduced ρ L (1 / T) n x x ≠ ∞ := by
    rw [reduced_eq hL ht]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono hfin (reduced_am hρ hL ht n x y)
  rw [reduced_real hL ht, reduced_real hL ht] at h
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  rw [← density_diag hρ hL hT n x, densityMatrix_eq (measurable_disk ρ) hL hT,
    densityMatrix_eq (measurable_disk ρ) hL hT, Complex.ofReal_re, Complex.ofReal_re]
  exact ⟨Complex.ofReal_im _, div_nonneg
    (openSum_nonneg (isDominated_planeKernel (measurable_disk ρ) L ht)) hp.le,
      div_le_div_of_nonneg_right (le_of_mul_le_mul_left h hf) hp.le⟩

end BoseGas2D.Gas.Disk

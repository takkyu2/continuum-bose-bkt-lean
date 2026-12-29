module

public import Bulk.Reduced
import Bulk.LimitLower

/-! # Finite-volume normalization and pointwise bound of the one-body kernel -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace Bulk.Kernel

open Limit

variable {v : Space → ℝ≥0∞} {L t T : ℝ} {n : ℕ}

theorem closed_pos (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    0 < closedSum L n (fun _ => 1) (planeKernel v L (1 / T)) := by
  have h := Tag.partition_pos hv hL hT n
  rwa [partitionFunction_zero hv.measurable hL hT, Complex.ofReal_re] at h

theorem reduced_real (hL : 0 < L) (ht : 0 < t) (hv : IsRepulsive v) (n : ℕ) (x y : Space) :
    (reduced v L t n x y).toReal =
      (n ! : ℝ) * openSum L n x y (planeKernel v L t) := by
  rw [reduced_eq hL ht hv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (openSum_nonneg (isDominated_planeKernel hv.measurable L ht))]

theorem density_diag (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x : Space) :
    (densityMatrix v L T n x x).re = (n + 1 : ℝ) / L ^ 3 := by
  have ht : 0 < 1 / T := one_div_pos.mpr hT
  have hp := closed_pos hv hL hT (n + 1)
  have h := congrArg ENNReal.toReal (reduced_diagonal hv hL ht n x)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hL.le _), reduced_real hL ht hv,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hp.le, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  rw [densityMatrix_eq hv.measurable hL hT, Complex.ofReal_re, div_eq_div_iff hp.ne'
    (by positivity)]
  apply mul_left_cancel₀ (show (n ! : ℝ) ≠ 0 by exact_mod_cast n.factorial_ne_zero)
  linarith

theorem density_bounds (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x y : Space) :
    (densityMatrix v L T n x y).im = 0 ∧
    0 ≤ (densityMatrix v L T n x y).re ∧
    (densityMatrix v L T n x y).re ≤ (n + 1 : ℝ) / L ^ 3 := by
  have ht : 0 < 1 / T := one_div_pos.mpr hT
  have hp := closed_pos hv hL hT (n + 1)
  have hfin : reduced v L (1 / T) n x x ≠ ∞ := by
    rw [reduced_eq hL ht hv]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono hfin (reduced_am hv hL ht n x y)
  rw [reduced_real hL ht hv, reduced_real hL ht hv] at h
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  rw [← density_diag hv hL hT n x, densityMatrix_eq hv.measurable hL hT,
    densityMatrix_eq hv.measurable hL hT, Complex.ofReal_re, Complex.ofReal_re]
  exact ⟨Complex.ofReal_im _, div_nonneg
    (openSum_nonneg (isDominated_planeKernel hv.measurable L ht)) hp.le,
      div_le_div_of_nonneg_right (le_of_mul_le_mul_left h hf) hp.le⟩

end Bulk.Kernel

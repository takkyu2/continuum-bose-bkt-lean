module

public import Bulk.SurfSymm

/-! # One replacement is the spatial integral of the one-particle density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

abbrev Z (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) :=
  ENNReal.ofReal (partitionFunction v L T n 0).re

lemma open_eq (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (n : ℕ) (x y : Space) :
    reduced v L (1/T) n x y =
      ((n ! : ℝ≥0∞) * Z v L T (n+1)) * ENNReal.ofReal (row v L T n x y) := by
  have ht := one_div_pos.mpr hT
  have hz := Tag.partition_pos hv hL hT (n+1)
  rw [partitionFunction_zero hv.measurable hL hT,Complex.ofReal_re] at hz
  have hn : 0 < (n ! : ℝ) := by exact_mod_cast n.factorial_pos
  have he : ((n ! : ℝ) * closedSum L (n+1) (fun _ => 1) (planeKernel v L (1/T))) *
      row v L T n x y = (reduced v L (1/T) n x y).toReal := by
    rw [row_eq hv hL hT,mul_div_cancel₀ _ (by positivity)]
  have hf : reduced v L (1/T) n x y ≠ ∞ := by
    rw [reduced_eq hL ht hv];exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  rw [Z,partitionFunction_zero hv.measurable hL hT,Complex.ofReal_re,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hn.le,← ENNReal.ofReal_mul (by positivity),he,ENNReal.ofReal_toReal hf]

lemma integrate_row (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    (∫⁻ x in cell L, ∫⁻ y, reduced v L (1/T) n x y ∂flat L) =
      (n ! : ℝ≥0∞) * Z v L T (n+1) * ENNReal.ofReal (spatialMoment v L T n 0) := by
  have hf : (n ! : ℝ≥0∞) * Z v L T (n+1) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have he (x : Space) :
      (∫⁻ y, reduced v L (1/T) n x y ∂flat L) =
      (V L)⁻¹ * ((n ! : ℝ≥0∞) * Z v L T (n+1) * ENNReal.ofReal (spatialMoment v L T n 0)) := by
    rw [flat,lintegral_smul_measure,smul_eq_mul,Half.box]
    simp_rw [open_eq hv hL hT]
    rw [lintegral_const_mul' _ _ hf,row_lintegral hv hL hT]
  simp_rw [he]
  rw [setLIntegral_const,Unfold.volume_cell hL,mul_comm _ (ENNReal.ofReal (L^3)),
    ← mul_assoc,ENNReal.mul_inv_cancel (V_ne hL) (V_fin L),one_mul]

end Bulk.Surf

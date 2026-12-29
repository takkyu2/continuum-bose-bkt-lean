module

public import Bulk.DilateIteration
public import Bulk.DilatePair

/-! # Exact scaling after removing the height cutoff -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dilate

open MeasureTheory Module Set
open scoped ENNReal Pointwise

variable {b L t T ρ : ℝ} {n : ℕ} {v w : Space → ℝ≥0∞}

theorem on_plane (hb : 0 < b) (hv : IsRepulsive v) (hw : IsRepulsive w)
    (h : related b v w) (hL : 0 < L) (hT : 0 < T)
    (X Y : Fin n → Space) :
    planeKernel w (b*L) (1/(T/b^2)) (b • X) (b • Y) =
      (b^(3*n))⁻¹ * planeKernel v L (1/T) X Y := by
  rw [Kernel.plane_eq hw (mul_pos hb hL) (by positivity),
    Kernel.plane_eq hv hL (one_div_pos.mpr hT),
    show 1/(T/b^2) = b^2 * (1/T) by field_simp,
    boundedKernel,boundedKernel,← tsum_mul_left]
  exact tsum_congr fun k => series hb (shifted_energy hb hv hw h hL) k _ (by positivity) X Y

theorem vector_shift (b L : ℝ) (X : Fin n → Space) (u : Fin n → Fin 3 → ℤ) :
    (fun i => b • X i + period (b*L) (u i)) =
      b • (fun i => X i + period L (u i)) := by
  funext i
  simp only [shift,Pi.smul_apply,smul_add]

theorem at_zero (hb : 0 < b) (hv : IsRepulsive v) (hw : IsRepulsive w)
    (h : related b v w) (hL : 0 < L) (hT : 0 < T)
    (X Y : Fin n → Space) :
    gibbsKernel w (b*L) (1/(T/b^2)) 0 (b • X) (b • Y) =
      (b^(3*n))⁻¹ • gibbsKernel v L (1/T) 0 X Y := by
  simp only [gibbsKernel, zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,
    Pi.smul_apply,vector_shift,on_plane hb hv hw h hL hT,Complex.ofReal_mul]
  rw [Complex.real_smul,tsum_mul_left]

end Bulk.Dilate

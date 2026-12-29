module

public import Gas.Density
public import BoseGas2D.Gas.LoopBoundsHeat
public import BoseGas2D.Gas.UnfoldLegs
import BoseGas2D.Gas.IdealRegionForm

/-! # Spatial moments of the one-body density kernel and its common row integral -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas

namespace Disk
open Limit LoopBounds Cut Block

variable {ρ L T : ℝ} {n : ℕ}

def row (ρ L T : ℝ) (n : ℕ) (x y : Plane) : ℝ :=
  (densityMatrix (disk ρ) L T n x y).re

theorem row_eq (ρ : ℝ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x y : Plane) :
    row ρ L T n x y = (reduced ρ L (1/T) n x y).toReal /
      ((n ! : ℝ) * closedSum L (n+1) (fun _ => 1) (planeKernel (disk ρ) L (1/T))) := by
  rw [row, densityMatrix_eq (measurable_disk ρ) hL hT, Complex.ofReal_re,
    reduced_real hL (one_div_pos.mpr hT)]
  have hf : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [mul_div_mul_left _ _ hf]

theorem row_symmetric (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x y : Plane) :
    row ρ L T n x y = row ρ L T n y x := by
  rw [row_eq ρ hL hT, row_eq ρ hL hT]
  have hr : reduced ρ L (1/T) n x y = reduced ρ L (1/T) n y x :=
    lintegral_congr fun _ => symHeat_comm hρ L (one_div_pos.mpr hT) _ _
  rw [hr]

theorem row_origin (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x y : Plane) :
    row ρ L T n x y = row ρ L T n 0 (y + -x) := by
  rw [row_eq ρ hL hT, row_eq ρ hL hT,
    ← reduced_translate hρ hL (one_div_pos.mpr hT) n x y (-x), add_neg_cancel]

theorem row_periodic (ρ : ℝ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x : Plane) :
    Periodic L fun y => ENNReal.ofReal (row ρ L T n x y) := by
  intro u y
  simp only [row_eq ρ hL hT]
  let g : Move (n+1) := ⟨1, Fin.cons u 0⟩
  have hr : reduced ρ L (1/T) n x (y + period L u) = reduced ρ L (1/T) n x y := by
    refine lintegral_congr fun X => ?_
    have he : (Fin.cons (y + period L u) X : Fin (n+1) → Plane) = move L g (Fin.cons y X) := by
      funext i
      cases i using Fin.cases <;> simp [move, g, Unfold.period_zero]
    rw [he, symHeat_right hL]
  rw [hr]

theorem row_measurable (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    Measurable (Function.uncurry (row ρ L T n)) := by
  have := isFiniteMeasure_cellVol hL n
  have hm : Measurable fun q : (Plane × Plane) × (Fin n → Plane) =>
      symHeat ρ L (1/T) (Fin.cons q.1.1 q.2 : Fin (n+1) → Plane) (Fin.cons q.1.2 q.2) :=
    measurable_two (measurable_symHeat hρ hL (one_div_pos.mpr hT))
      (Unfold.measurable_cons measurable_fst.fst measurable_snd)
      (Unfold.measurable_cons measurable_fst.snd measurable_snd)
  have hi : Measurable fun q : Plane × Plane => reduced ρ L (1/T) n q.1 q.2 :=
    hm.lintegral_prod_right'
  change Measurable fun q : Plane × Plane => row ρ L T n q.1 q.2
  simp only [row_eq ρ hL hT]
  exact hi.ennreal_toReal.div_const _

theorem row_nonneg (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x y : Plane) :
    0 ≤ row ρ L T n x y := (density_bounds hρ hL hT n x y).2.1

theorem section_meas {f : Plane → Plane → ℝ}
    (h : Measurable (Function.uncurry f)) (x : Plane) : Measurable (f x) :=
  h.comp ((measurable_const (a := x)).prodMk (measurable_id (α := Plane)))

theorem row_meas (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x : Plane) :
    Measurable (row ρ L T n x) :=
  section_meas (row_measurable hρ hL hT n) x

theorem int_row (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x : Plane) :
    IntegrableOn (row ρ L T n x) (cell L) := by
  have hc : volume (cell L) < ∞ := by rw [volume_cell hL]; exact ENNReal.ofReal_lt_top
  refine (integrableOn_const (C := (n+1:ℝ)/L^2) (ne_of_lt hc)).mono'
    (row_meas hρ hL hT n x).aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (row_nonneg hρ hL hT n x y)]
  exact (density_bounds hρ hL hT n x y).2.2

theorem moment_zero (ρ L T : ℝ) (n : ℕ) :
    spatialMoment ρ L T n 0 = ∫ y in cell L, row ρ L T n 0 y := by
  simp only [spatialMoment, row, pow_zero, one_mul]

theorem moment_nonneg (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n k : ℕ) :
    0 ≤ spatialMoment ρ L T n k :=
  integral_nonneg fun y => mul_nonneg (pow_nonneg (Unfold.torusNorm_nonneg L y) k)
    (row_nonneg hρ hL hT n 0 y)

theorem row_lintegral (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x : Plane) :
    (∫⁻ y in cell L, ENNReal.ofReal (row ρ L T n x y)) =
      ENNReal.ofReal (spatialMoment ρ L T n 0) := by
  rw [moment_zero, ofReal_integral_eq_lintegral_ofReal (int_row hρ hL hT n 0)
    (.of_forall (row_nonneg hρ hL hT n 0))]
  refine Eq.trans ?_ (IdealRegion.lintegral_cell_add hL
    (row_meas hρ hL hT n 0).ennreal_ofReal (row_periodic ρ hL hT n 0) (-x))
  exact lintegral_congr fun y => congrArg ENNReal.ofReal (row_origin hρ hL hT n x y)

theorem row_integral (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x : Plane) :
    (∫ y in cell L, row ρ L T n x y) = spatialMoment ρ L T n 0 := by
  have h := row_lintegral hρ hL hT n x
  rw [← ofReal_integral_eq_lintegral_ofReal (int_row hρ hL hT n x)
     (.of_forall (row_nonneg hρ hL hT n x))] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (row_nonneg hρ hL hT n x))
    (moment_nonneg hρ hL hT n 0)).mp h

end Disk
end BoseGas2D.Gas

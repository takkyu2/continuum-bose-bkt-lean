module

public import Bulk.Density
public import Bulk.LoopBoundsHeat
public import Bulk.UnfoldLegs
public import Bulk.IdealRegionForm

/-! # Spatial moments of the one-body density kernel and its common row integral -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace Bulk.Kernel
open Limit LoopBounds Cut Block Unfold

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

def row (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (x y : Space) : ℝ :=
  (densityMatrix v L T n x y).re

theorem row_eq (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x y : Space) :
    row v L T n x y = (reduced v L (1/T) n x y).toReal /
      ((n ! : ℝ) * closedSum L (n+1) (fun _ => 1) (planeKernel v L (1/T))) := by
  rw [row, densityMatrix_eq hv.measurable hL hT, Complex.ofReal_re,
    reduced_real hL (one_div_pos.mpr hT) hv]
  have hf : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [mul_div_mul_left _ _ hf]

theorem row_symmetric (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x y : Space) :
    row v L T n x y = row v L T n y x := by
  rw [row_eq hv hL hT, row_eq hv hL hT]
  have hr : reduced v L (1/T) n x y = reduced v L (1/T) n y x :=
    lintegral_congr fun _ => symHeat_comm hv hL (one_div_pos.mpr hT) _ _
  rw [hr]

theorem row_origin (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x y : Space) :
    row v L T n x y = row v L T n 0 (y + -x) := by
  rw [row_eq hv hL hT, row_eq hv hL hT,
    ← reduced_translate hv hL (one_div_pos.mpr hT) n x y (-x), add_neg_cancel]

theorem row_periodic (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x : Space) :
    Periodic L fun y => ENNReal.ofReal (row v L T n x y) := by
  intro u y
  simp only [row_eq hv hL hT]
  let g : Move (n+1) := ⟨1, Fin.cons u 0⟩
  have hr : reduced v L (1/T) n x (y + period L u) = reduced v L (1/T) n x y := by
    refine lintegral_congr fun X => ?_
    have he : (Fin.cons (y + period L u) X : Fin (n+1) → Space) = move L g (Fin.cons y X) := by
      funext i
      cases i using Fin.cases <;> simp [move, g, Unfold.period_zero]
    rw [he, symHeat_right hL]
  rw [hr]

theorem row_measurable (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    Measurable (Function.uncurry (row v L T n)) := by
  have := isFiniteMeasure_cellVol hL n
  have hm : Measurable fun q : (Space × Space) × (Fin n → Space) =>
      symHeat v L (1/T) (Fin.cons q.1.1 q.2 : Fin (n+1) → Space) (Fin.cons q.1.2 q.2) :=
    measurable_two (measurable_symHeat hv hL (one_div_pos.mpr hT))
      (Unfold.measurable_cons measurable_fst.fst measurable_snd)
      (Unfold.measurable_cons measurable_fst.snd measurable_snd)
  have hi : Measurable fun q : Space × Space => reduced v L (1/T) n q.1 q.2 :=
    hm.lintegral_prod_right'
  change Measurable fun q : Space × Space => row v L T n q.1 q.2
  simp only [row_eq hv hL hT]
  exact hi.ennreal_toReal.div_const _

theorem row_nonneg (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x y : Space) :
    0 ≤ row v L T n x y := (density_bounds hv hL hT n x y).2.1

theorem section_meas {f : Space → Space → ℝ}
    (h : Measurable (Function.uncurry f)) (x : Space) : Measurable (f x) :=
  h.comp ((measurable_const (a := x)).prodMk (measurable_id (α := Space)))

theorem row_meas (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x : Space) :
    Measurable (row v L T n x) :=
  section_meas (row_measurable hv hL hT n) x

theorem int_row (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x : Space) :
    IntegrableOn (row v L T n x) (cell L) := by
  have hc : volume (cell L) < ∞ := by rw [volume_cell hL]; exact ENNReal.ofReal_lt_top
  refine (integrableOn_const (C := (n+1:ℝ)/L^3) (ne_of_lt hc)).mono'
    (row_meas hv hL hT n x).aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (row_nonneg hv hL hT n x y)]
  exact (density_bounds hv hL hT n x y).2.2

theorem moment_zero (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) :
    spatialMoment v L T n 0 = ∫ y in cell L, row v L T n 0 y := by
  simp only [spatialMoment, row, pow_zero, one_mul]

theorem moment_nonneg (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n k : ℕ) :
    0 ≤ spatialMoment v L T n k :=
  integral_nonneg fun y => mul_nonneg (pow_nonneg (Unfold.torusNorm_nonneg L y) k)
    (row_nonneg hv hL hT n 0 y)

theorem row_lintegral (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x : Space) :
    (∫⁻ y in cell L, ENNReal.ofReal (row v L T n x y)) =
      ENNReal.ofReal (spatialMoment v L T n 0) := by
  rw [moment_zero, ofReal_integral_eq_lintegral_ofReal (int_row hv hL hT n 0)
    (.of_forall (row_nonneg hv hL hT n 0))]
  refine Eq.trans ?_ (IdealRegion.lintegral_cell_add hL
    (row_meas hv hL hT n 0).ennreal_ofReal (row_periodic hv hL hT n 0) (-x))
  exact lintegral_congr fun y => congrArg ENNReal.ofReal (row_origin hv hL hT n x y)

theorem row_integral (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x : Space) :
    (∫ y in cell L, row v L T n x y) = spatialMoment v L T n 0 := by
  have h := row_lintegral hv hL hT n x
  rw [← ofReal_integral_eq_lintegral_ofReal (int_row hv hL hT n x)
     (.of_forall (row_nonneg hv hL hT n x))] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (row_nonneg hv hL hT n x))
    (moment_nonneg hv hL hT n 0)).mp h

end Bulk.Kernel

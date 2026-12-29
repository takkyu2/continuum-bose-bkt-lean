module

public import Gas.Reduced
import BoseGas2D.Gas.UnfoldGrid

/-! # Removing the interactions of one labelled trajectory -/

public section
open MeasureTheory Equiv Filter Topology
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Tag

open Unfold Cut
variable {ρ L T t h : ℝ} {n : ℕ} {v : ℝ → ℝ≥0∞}

theorem tail_energy (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (x : Plane) (X : Fin n → Plane) :
    energy v L m X ≤ energy v L m (Fin.cons x X : Fin (n+1) → Plane) := by
  unfold energy
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simp only [Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ, Fin.succ_inj,
    Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _), ite_true, ite_false, zero_add, Finset.sum_add_distrib]
  exact le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_left (by positivity))

theorem grid_start (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (hh : 0 < h)
    (x y : Plane) (X Y : Fin n → Plane) :
    ENNReal.ofReal (gridKernel (energy v L m) h 0
      (Fin.cons x X : Fin (n+1) → Plane) (Fin.cons y Y)) ≤
      ENNReal.ofReal (heat h (y-x)) * ENNReal.ofReal (gridKernel (energy v L m) h 0 X Y) := by
  rw [ofReal_gridKernel_zero hh,ofReal_gridKernel_zero hh,ofReal_freeKernel hh,
    ofReal_freeKernel hh,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [mul_left_comm (ENNReal.ofReal (heat _ _))]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (tail_energy _ _ _ _ _) (neg_nonpos.mpr hh.le)))) _

theorem grid_detach (hv : Measurable v) (L : ℝ) (m : ℕ) (hh : 0 < h) (j : ℕ)
    (x y : Plane) (X Y : Fin n → Plane) :
    ENNReal.ofReal (gridKernel (energy v L m) h j
      (Fin.cons x X : Fin (n+1) → Plane) (Fin.cons y Y)) ≤
      ENNReal.ofReal (heat (((j : ℝ) + 1) * h) (y-x)) *
        ENNReal.ofReal (gridKernel (energy v L m) h j X Y) := by
  induction j generalizing x X with
  | zero => simpa using grid_start v L m hh x y X Y
  | succ j ih =>
    have hu := measurable_energy (ι := Fin n) hv L m
    have hv' := measurable_energy (ι := Fin (n+1)) hv L m
    have hm {a : ℕ} (ha : Measurable (energy (ι := Fin a) v L m)) (A B : Fin a → Plane) :
        Measurable fun Q => ENNReal.ofReal (gridKernel (energy v L m) h 0 A Q) *
          ENNReal.ofReal (gridKernel (energy v L m) h j Q B) :=
      (IsInvariantKernel.measurable_right (measurable_ofReal_gridKernel ha h _) A).mul
        (IsInvariantKernel.measurable_left (measurable_ofReal_gridKernel ha h _) B)
    rw [ofReal_gridKernel_succ' hv' (energy_nonneg _ _ _) hh,volume_pi,
      lintegral_pi_cons _ (hm hv' _ _),ofReal_gridKernel_succ' hu (energy_nonneg _ _ _) hh,
      Nat.cast_succ,show ((j : ℝ)+1+1)*h = h + (j+1)*h by ring,
      ← lintegral_heat_mul_heat hh (by positivity), ← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_mono fun z => ?_
    rw [← lintegral_const_mul _ (hm hu _ _),volume_pi]
    refine lintegral_mono fun Z => ?_
    exact (mul_le_mul' (grid_start v L m hh x z X Z) (ih z Z)).trans_eq (by ring)

open Disk

theorem detach (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t)
    (x y : Plane) (X Y : Fin n → Plane) :
    lifted ρ L t (Fin.cons x X : Fin (n+1) → Plane) (Fin.cons y Y) ≤
      ENNReal.ofReal (heat t (y-x)) * lifted ρ L t X Y := by
  unfold lifted
  rw [plane_eq hρ L ht,plane_eq hρ L ht]
  have hv := measurable_disk ρ
  refine le_of_tendsto_of_tendsto'
    ((ENNReal.continuous_ofReal.tendsto _).comp (Limit.tendsto_gridKernel_energy hv L ht 1 _ _))
    (ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp
      (Limit.tendsto_gridKernel_energy hv L ht 1 _ _)) (Or.inr ENNReal.ofReal_ne_top)) fun j => ?_
  have h := grid_detach hv L 1 (by positivity : 0 < t / ((j : ℝ)+1)) j x y X Y
  rw [mul_div_cancel₀ t (by positivity : (j : ℝ)+1 ≠ 0)] at h
  exact h

end BoseGas2D.Gas.Tag

module

public import Bulk.ArcCharge

/-! # Per-pair average over all slices of one period -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Arc
open MeasureTheory Set Filter Topology Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {k j m n i B : ℕ} {L T h I D x y ε η q z : ℝ}
open BoseGas2D.Gas (links measurable_links)
open BoseGas2D.Gas.LoopBounds (blockKernel)
open Bulk.LoopBounds

lemma average_of (hv : IsRepulsive v) {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (m : ℕ) {j k : ℕ} (hk : 1 ≤ k) (ht : j*h+h = 1)
    (c d : Fin k) {y : ℝ} (hy : 0 ≤ y)
    (hC : ∀ i : Fin (j+1),
      (∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w *
        pairValue v L (w c i - w d i) ∂(Measure.pi fun _ => cellLegs L j)) ≤
      ENNReal.ofReal (L^3) * (pheat L k 0 * ENNReal.ofReal y)) :
    ∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w * ENNReal.ofReal (legEnergy v L h m (w c) (w d))
      ∂(Measure.pi fun _ => cellLegs L j) ≤
      (∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w ∂(Measure.pi fun _ => cellLegs L j)) *
        ENNReal.ofReal y := by
  let D := fun w : Fin k → Fin (j + 1) → Space => links (blockKernel (hop L h)) (finRotate k) w
  let I := fun i (w : Fin k → Fin (j+1) → Space) => pairValue v L (w c i - w d i)
  let a := ENNReal.ofReal h
  have hu := strength_nn v
  have hp (i : Fin (j + 1)) : Measurable (I i) :=
    (measurable_pairValue hv.measurable L).comp (by fun_prop)
  have hD : Measurable D := measurable_links (measurable_blockKernel _ _) _
  have hI : ∀ i, Measurable fun w : Fin k → Fin (j + 1) → Space => D w * I i w :=
    fun i => hD.mul (hp i)
  have hpt (w : Fin k → Fin (j + 1) → Space) :
      D w * ENNReal.ofReal (legEnergy v L h m (w c) (w d)) ≤
        ∑ i, a * (D w * I i w) := by
    rw [legEnergy, ENNReal.ofReal_mul hh.le, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => ENNReal.toReal_nonneg), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hfin : min (pairValue v L (w c i - w d i)) (m : ℝ≥0∞) ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top _))
    rw [ENNReal.ofReal_toReal hfin]
    refine (mul_le_mul_right (mul_le_mul_right (min_le_left _ _) _) _).trans_eq ?_
    exact mul_left_comm _ _ _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun i _ => (hI i).const_mul a, cycle_mass hL hh hk]
  let Q := ENNReal.ofReal (L^3) * pheat L (k) 0
  refine (Finset.sum_le_sum (g := fun _ => a * (Q *
    ENNReal.ofReal y)) fun i _ => ?_).trans_eq ?_
  · rw [lintegral_const_mul _ (hI i)]
    refine mul_le_mul_right ((hC i).trans_eq ?_) _
    unfold Q
    rw [mul_assoc]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,ht,mul_one]
  change _ = Q * _
  calc
    _ = Q * (↑(j + 1 : ℕ) * a * ENNReal.ofReal y) := by ring
    _ = _ := by
      unfold a
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      push_cast
      rw [add_one_mul,ht,ENNReal.ofReal_one,one_mul]

lemma average (hv : IsRepulsive v) {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (m : ℕ) {j k : ℕ} (hk : 1 ≤ k) (ht : j*h+h = 1) (hl : Near L k)
    (c d : Fin k) (hcd : c ≠ d) :
    ∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w * ENNReal.ofReal (legEnergy v L h m (w c) (w d))
      ∂(Measure.pi fun _ => cellLegs L j) ≤
      (∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w ∂(Measure.pi fun _ => cellLegs L j)) *
        ENNReal.ofReal (charge v c d) :=
  average_of hv hL hh m hk ht c d (charge_nn v c d) (charged hv hL hh ht hl hcd)

end Bulk.Arc

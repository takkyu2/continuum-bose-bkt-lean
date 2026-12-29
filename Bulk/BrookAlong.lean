module

public import Bulk.BrookLoop
public import Bulk.LegsBasic

/-! # Time averaging a nonnegative spatial bound along an interaction grid -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}
open BoseGas2D.Gas (links pairSum)
open BoseGas2D.Gas.LoopBounds

open Kernel Limit

lemma measurable_block (h : ℝ) (j : ℕ) :
    Measurable (Function.uncurry (blockKernel (walk h) (m:=j+1))) := by
  unfold Function.uncurry blockKernel
  refine Finset.measurable_prod _ fun i _ => walk_meas (by fun_prop) ?_
  unfold blockNext
  split <;> fun_prop

lemma loop_meas (h : ℝ) (j k : ℕ) : Measurable (loop h j k) :=
  BoseGas2D.Gas.measurable_links (measurable_block h j) _

lemma along {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {D : Ω → ℝ≥0∞}
    {P Q : Ω → Fin (j+1) → Space} (hv : IsRepulsive v) (hh : 0 < h) (m : ℕ)
    (hD : Measurable D) (hP : Measurable P) (hQ : Measurable Q) :
    (∫⁻ w, D w * ENNReal.ofReal (legEnergy v L h m (P w) (Q w)) ∂ν) ≤
      ∑ i, ENNReal.ofReal h * ∫⁻ w, D w * pairValue v L (P w i - Q w i) ∂ν := by
  have hm (i : Fin (j+1)) : Measurable fun w => D w * pairValue v L (P w i - Q w i) :=
    hD.mul ((measurable_pairValue hv.measurable L).comp (by fun_prop))
  simp_rw [← lintegral_const_mul _ (hm _)]
  rw [← lintegral_finsetSum _ (fun i _ => (hm i).const_mul _)]
  refine lintegral_mono fun w => ?_
  rw [legEnergy,ENNReal.ofReal_mul hh.le,ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => ENNReal.toReal_nonneg),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hfin : min (pairValue v L (P w i - Q w i)) (m : ℝ≥0∞) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top _))
  rw [ENNReal.ofReal_toReal hfin,mul_left_comm (D w)]
  exact mul_le_mul_right (mul_le_mul_right (min_le_left _ _) _) _

end Bulk.Brook

module

public import Bulk.Bridge
import BoseGas2D.Gas.LoopGasSplit

/-! # The thermal scale of two-point returns in three dimensions -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.LoopBounds
namespace Bulk
open Bulk.LoopBounds
variable {v : Space → ℝ≥0∞}

def thermal (T : ℝ) := T ^ (3/2:ℝ)

lemma vacuum_pos {k : ℕ} (hk : 1 ≤ k) : 0 < vacuum k := by
  have : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold vacuum
  positivity

lemma thermal_pos {T : ℝ} (hT : 0 < T) : 0 < thermal T := by unfold thermal; positivity

lemma thermal_time {T : ℝ} (hT : 0 < T) : 1 / T * thermal T = Real.sqrt T := by
  rw [thermal,Real.sqrt_eq_rpow,show (3/2:ℝ) = 1 + 1/2 by norm_num,
      Real.rpow_add hT,Real.rpow_one]
  field_simp

lemma bare {T : ℝ} (hT : 0 < T) (k : ℕ) :
    (4 * Real.pi * (k * (1/T))) ^ (-(3/2:ℝ)) = vacuum k * thermal T := by
  rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity),one_div,
    Real.inv_rpow hT.le, Real.rpow_neg hT.le, inv_inv]
  rfl

def traceUnit : ℝ := (pheat 1 1 0).toReal

lemma traceUnit_nn : 0 ≤ traceUnit := ENNReal.toReal_nonneg

lemma trace_bound {T L : ℝ} (hT : 0 < T) (hL : 0 < L) (hbox : 1/T ≤ L^2) :
    pheat L (1/T) 0 ≤ ENNReal.ofReal (traceUnit * thermal T) := by
  rw [traceUnit,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (pheat_ne_top one_pos one_pos _)]
  unfold pheat
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [← ENNReal.ofReal_mul (heat_nonneg (by positivity) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hper : period L u = L • period 1 u := by ext i; simp [period]
  simp only [zero_add,heat,hper,norm_smul,Real.norm_eq_abs, abs_of_pos hL,mul_one]
  rw [Real.mul_rpow (by positivity) (by positivity),one_div,Real.inv_rpow hT.le,
    Real.rpow_neg hT.le,inv_inv]
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (by positivity)) (by positivity)
  rw [mul_pow,← one_div]
  field_simp
  have ht := (div_le_iff₀ hT).mp hbox
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖period 1 u‖)]

def selfCost (v : Space → ℝ≥0∞) (k : ℕ) : ℝ := traceUnit^2 * strength v / vacuum k

lemma selfCost_nn (v : Space → ℝ≥0∞) {k : ℕ} (hk : 1 ≤ k) : 0 ≤ selfCost v k :=
  div_nonneg (mul_nonneg (sq_nonneg _) (strength_nn v)) (vacuum_pos hk).le

lemma return_cost {T L : ℝ} (hT : 0 < T) (hL : 0 < L) (hbox : 1/T ≤ L^2)
    {k : ℕ} (hk : 1 ≤ k) :
    pheat L (1/T) 0 ^ 2 * ENNReal.ofReal (strength v) ≤
      pheat L (k * (1/T)) 0 * ENNReal.ofReal (selfCost v k * thermal T) := by
  have hn := strength_nn v
  have hu := traceUnit_nn
  have hp := thermal_pos hT
  have hk' := vacuum_pos hk
  refine le_trans (mul_le_mul_left (pow_le_pow_left₀ zero_le (trace_bound hT hL hbox) 2) _)
    (le_trans ?_ (mul_le_mul_left le_pheat_zero _))
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    bare hT,← ENNReal.ofReal_mul (by positivity)]
  unfold selfCost
  apply le_of_eq
  congr 1
  field_simp

lemma self_average_bound (hv : IsRepulsive v) {L h T : ℝ} (hL : 0 < L) (hh : 0 < h)
    (m : ℕ) {j k : ℕ} (hk : 1 ≤ k) (ht : j*h+h = 1/T)
    {P : ℝ} (hP : 0 ≤ P)
    (hcap : pheat L (1/T) 0 ^ 2 * ENNReal.ofReal (strength v) ≤
      pheat L (k * (1/T)) 0 * ENNReal.ofReal (selfCost v k * P))
    (c d : Fin k) (hcd : c ≠ d) :
    ∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w * ENNReal.ofReal (legEnergy v L h m (w c) (w d))
      ∂(Measure.pi fun _ => cellLegs L j) ≤
      (∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w ∂(Measure.pi fun _ => cellLegs L j)) *
        ENNReal.ofReal (selfCost v k * (1/T * P)) := by
  have hT : 0 < T := one_div_pos.mp (ht ▸ (by positivity : 0 < j*h+h))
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
  let Q := ENNReal.ofReal (L^3) * pheat L (k * (1/T)) 0
  refine (Finset.sum_le_sum (g := fun _ => a * (Q *
    ENNReal.ofReal (selfCost v k * P))) fun i _ => ?_).trans_eq ?_
  · rw [lintegral_const_mul _ (hI i)]
    refine mul_le_mul_right ((pair_mark hv hL hh hcd i).trans ?_) _
    unfold Q
    rw [ht,mul_assoc (ENNReal.ofReal (L^3)) (pheat L _ _)]
    exact mul_le_mul_right hcap _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,ht]
  change _ = Q * _
  calc
    _ = Q * (↑(j + 1 : ℕ) * a * ENNReal.ofReal (selfCost v k * P)) := by ring
    _ = _ := by
      congr 1
      unfold a
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      rw [add_one_mul,ht,mul_left_comm]

lemma self_average (hv : IsRepulsive v) {L h T : ℝ} (hL : 0 < L) (hh : 0 < h)
    (m : ℕ) {j k : ℕ} (hk : 1 ≤ k) (hT : 0 < T) (ht : j*h+h = 1/T)
    (hbox : 1/T ≤ L^2) (c d : Fin k) (hcd : c ≠ d) :
    ∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w * ENNReal.ofReal (legEnergy v L h m (w c) (w d))
      ∂(Measure.pi fun _ => cellLegs L j) ≤
      (∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w ∂(Measure.pi fun _ => cellLegs L j)) *
        ENNReal.ofReal (selfCost v k * Real.sqrt T) := by
  rw [← thermal_time hT]
  exact self_average_bound hv hL hh m hk ht (thermal_pos hT).le (return_cost hT hL hbox hk) c d hcd

end Bulk

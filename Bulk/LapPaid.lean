module

public import Bulk.LapCircle
public import Bulk.LapImage

/-! # Paying the full interacting insertion cost of a fast cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lap

open MeasureTheory Filter Topology Set Limit Tag
open BoseGas2D.Gas (pairSum part orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T ρ D A : ℝ} {n : ℕ}

def cutoff (v : Space → ℝ≥0∞) (ρ D T : ℝ) :=
  speed (max 0 (Real.log (insertionCost v ρ T 2))) D T

lemma cutoff_pos (v : Space → ℝ≥0∞) (ρ : ℝ) (hD : 0 < D) (hT : 0 < T) :
    0 < cutoff v ρ D T := speed_pos (le_max_left _ _) hD hT

theorem one_length (hv : IsRepulsive v) (hρ : 0 < ρ) (hD : 0 < D) (hT : 0 < T)
    (hL : max 1 (Real.sqrt (1/T)) ≤ L) (hn : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^3)
    (m j k : ℕ) (hk : k < n+1) :
    circle (planeLegs L j) (liftKernel L (1/T/(j+1))) (penalty L (cutoff v ρ D T) (k+1)) (k+1) *
      torusPart v L T m j (n-k) ≤
    ENNReal.ofReal (L^3 * (factor T * Real.exp (-(D*L) - (k+1:ℕ)))) *
      torusPart v L T m j (n+1) := by
  have hl := one_pos.trans_le ((le_max_left _ _).trans hL)
  have hj : (0:ℝ) < j+1 := by positivity
  have hr := ratio_many hv hρ hl hT (by norm_num : (0:ℝ) < 2) m j (n+1) hn (k+1) hk
  rw [Nat.add_sub_add_right] at hr
  rw [Unfold.circle_eq hl (div_pos (one_div_pos.mpr hT) hj),mul_div_cancel₀ _ hj.ne',
    ← Nat.cast_add_one]
  refine (mul_le_mul_right hr _).trans ?_
  rw [← mul_assoc,mul_assoc (ENNReal.ofReal (L^3)),ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (mul_le_mul_right ?_ _) _
  exact sum_image (cost_pos hρ hT (by norm_num : (0:ℝ) < 2)) hD hT hL (Nat.succ_pos k)

lemma series (n : ℕ) : (∑ k ∈ Finset.range (n+1), Real.exp (-(D*L) - (k+1:ℕ))) ≤
    Real.exp (-(D*L)) := by
  have h (k : ℕ) : Real.exp (-(D*L) - (k+1:ℕ)) ≤
      Real.exp (-(D*L) - k) - Real.exp (-(D*L) - ((k+1:ℕ):ℝ)) := by
    rw [le_sub_iff_add_le,← two_mul]
    have hx : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,Nat.cast_add_one]
    ring_nf
  refine (Finset.sum_le_sum (fun k _ => h k)).trans ?_
  rw [Finset.sum_range_sub' (fun k => Real.exp (-(D*L) - (k:ℕ)))]
  simp
  positivity

theorem all_lengths (hv : IsRepulsive v) (hρ : 0 < ρ) (hD : 0 < D) (hT : 0 < T)
    (hL : max 1 (Real.sqrt (1/T)) ≤ L) (hn : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^3) (m j : ℕ) :
    (∑ k ∈ Finset.range (n+1),
      circle (planeLegs L j) (liftKernel L (1/T/(j+1))) (penalty L (cutoff v ρ D T) (k+1)) (k+1) *
      torusPart v L T m j (n-k)) ≤
    ENNReal.ofReal (L^3 * (factor T * Real.exp (-(D*L)))) * torusPart v L T m j (n+1) := by
  have hl := one_pos.trans_le ((le_max_left _ _).trans hL)
  have hf := factor_pos hT
  refine (Finset.sum_le_sum (fun k hk => one_length hv hρ hD hT hL hn m j k
    (Finset.mem_range.mp hk))).trans ?_
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),
    ← Finset.mul_sum,← Finset.mul_sum]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (series n) hf.le) (by positivity))) _

end Bulk.Lap

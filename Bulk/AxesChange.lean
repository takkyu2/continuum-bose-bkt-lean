module

public import Bulk.AxesDetect

/-! # Uniform control of all twisting angles via the zero-winding sector -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Axes

open MeasureTheory Set
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

open Cut Bulk.Vector

lemma variation (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space) (θ : ℝ) :
    (partitionFunction v L T n 0).re - (twistedZ v L T n z θ).re ≤ 2 * part v L T n := by
  have ht := one_div_pos.mpr hT
  rw [← zero hv.measurable hL hT n z,char_eq hv hL hT,char_eq hv hL hT,char_zero,part,
    ← mul_sub,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [char,← (wt_summable hv hL ht n).tsum_sub (summable_cos hv hL ht n z θ),← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun g => ?_)
    ((wt_summable hv hL ht n).sub (summable_cos hv hL ht n z θ))
    ((part_sum hv hL hT n).mul_left 2)
  simpa only [mul_sub,mul_one,mul_left_comm (wt v L (1/T) g) 2] using
    mul_le_mul_of_nonneg_left (deficit g.shift z θ) (wt_pos hv L ht g)

theorem change_bound (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ)
    (z : Space) (θ : ℝ) :
    1 - (twistedZ v L T n z θ).re / (partitionFunction v L T n 0).re ≤
      2 * boseMean v L T n (fun _ => nonzero) := by
  have hp := Tag.partition_pos hv hL hT n
  rw [probability hv hL hT,← mul_div_assoc,← div_self hp.ne',← sub_div]
  exact div_le_div_of_nonneg_right (variation hv hL hT n z θ) hp.le

theorem event_bound (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    {A : ℝ} (h : ∀ e, superfluidFraction (moved e v) L T n ≤ A) :
    boseMean v L T n (fun _ => nonzero) ≤ 6 * n / (L^2*T) * A := by
  have hp := Tag.partition_pos hv hL hT n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [probability hv hL hT]
  refine (div_le_div_of_nonneg_right (part_bound hv hL hT n) hp.le).trans ?_
  rw [Finset.sum_div]
  have hu (i : Fin 3) :
      moment v L T n (basis i) / (partitionFunction v L T n 0).re ≤ 2*n/(L^2*T)*A := by
    have hi := (coord hv hL hT n i).trans_le (h (swap 0 i))
    rw [evaluate hv hL hT] at hi
    field_simp at hi ⊢
    nlinarith
  refine (Finset.sum_le_sum fun i _ => hu i).trans_eq ?_
  rw [Fin.sum_univ_three]
  ring

lemma free_change {x p : ℝ} (hx : 1 - x ≤ 2*p) (hp : p ≤ 1/4) (hp₀ : 0 ≤ p) :
    -Real.log x ≤ 4*p := by
  have h : 0 < x := by linarith
  have h₁ : x⁻¹ ≤ 1 + 4*p := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith [mul_nonneg hp₀ (show 0 ≤ 2*x - 1 by linarith)]
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at ht
  linarith

end Bulk.Axes

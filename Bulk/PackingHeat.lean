module

public import Bulk.PeierlsSum
public import Bulk.Profile
public import Bulk.ChoiceTorus
public import Bulk.SpreadSeed

/-! # Packing an arbitrary separated family under a heat kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

def K : ℝ := (2:ℝ)^(3/2:ℝ) * Real.exp 1 / Spread.vol 1

lemma K_pos : 0 < K :=
  div_pos (by positivity) (Spread.vol_pos one_pos)

lemma at_center (ht : 0 < t) (hr : 0 < r) (htr : r ≤ √t) (x : Space) :
    ENNReal.ofReal (heat t x) ≤ ENNReal.ofReal (K / r^3) *
      ∫⁻ y in ball x r, ENNReal.ofReal (heat (2*t) y) := by
  have hv : volume (ball x r) = ENNReal.ofReal (r^3*Spread.vol 1) := by
    rw [← Spread.vol_eq hr.le,Measure.addHaar_ball_center,Spread.vol,measureReal_def,
      ENNReal.ofReal_toReal measure_ball_ne_top]
  have h0 := Spread.vol_pos one_pos
  have hk := K_pos
  have he : r^2/(4*t) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt ht.le]
  have hh := Unfold.heat_nonneg ht x
  have hq : ENNReal.ofReal (heat t x) =
      ∫⁻ _ : Space in ball x r, ENNReal.ofReal (heat t x/(r^3*Spread.vol 1)) := by
    rw [setLIntegral_const,hv,← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ (by positivity)]
  rw [hq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
  have hw := Peierls.heat_le_shift ht x (y-x)
    (show ‖y-x‖ ≤ r by rw [← dist_eq_norm];exact (mem_ball.mp hy).le)
  rw [show x+(y-x)=y by abel] at hw
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity)]
  have h2 := Unfold.heat_nonneg (by positivity : 0 < 2*t) y
  refine hw.trans (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr he) (by positivity)) h2) (le_of_eq ?_))
  unfold K
  field_simp

lemma packing {α : Type} [Countable α] (ht : 0 < t) (hr : 0 < r) (htr : r ≤ √t)
    (c : α → Space) (hdis : Pairwise (fun i j => Disjoint (ball (c i) r) (ball (c j) r))) :
    ∑' i, ENNReal.ofReal (heat t (c i)) ≤ ENNReal.ofReal (K / r^3) := by
  refine le_trans (ENNReal.tsum_le_tsum fun i => at_center ht hr htr (c i)) ?_
  rw [ENNReal.tsum_mul_left,← lintegral_iUnion (s := fun i => ball (c i) r)
    (fun _ => measurableSet_ball) hdis]
  refine mul_le_of_le_one_right (by exact zero_le) ?_
  exact (setLIntegral_le_lintegral _ _).trans_eq (lintegral_heat (by positivity))

end Bulk.Packing

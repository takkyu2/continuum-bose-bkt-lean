module

public import Bulk.EstuaryInsert
public import Bulk.FreePathsLong

/-! # Control of a distant mark by a mixture of initial balls -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inlet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Estuary
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}

def mix (L R : ℝ) (o x : Space) :=
  ∫⁻ z, walk (R^2) 0 z * disk L (4*R) (o-z) x

@[fun_prop] lemma mix_meas (L R : ℝ) (o : Space) : Measurable (mix L R o) := by
  unfold mix;apply Measurable.lintegral_prod_right;fun_prop

lemma mix_le (hR : 0 < R) (L : ℝ) (o x : Space) : mix L R o x ≤ 1 := by
  refine le_trans ?_ (walk_int (pow_pos hR 2) 0).le
  exact lintegral_mono fun z => mul_le_of_le_one_right' (by unfold disk;split <;> simp)

def unit := Bulk.heat 1 0 * Spread.vol 1

lemma unit_pos : 0 < unit := mul_pos (Brook.peak_pos one_pos) (Spread.vol_pos one_pos)

lemma far (hi : Inside L (2*R) o y) (he : ¬Inside L (4*R) o x) :
    2*R ≤ ‖y-x‖ := by
  rw [norm_sub_rev]
  simpa [period_zero] using far_norm hi (show ¬ Inside L (2*(2*R)) o x by rw [show 2*(2*R)=4*R by ring];exact he) 0

lemma mix_lower (hR : 0 < R) (hi : Inside L (2*R) o y) (he : ¬Inside L (4*R) o x) :
    ENNReal.ofReal (unit * Real.exp (-(‖y-x‖^2/R^2))) ≤ mix L R o x := by
  have hy := far hi he
  have ht := pow_pos hR 2
  have h₀ := Brook.peak_pos ht
  let v := Real.exp (-(‖y-x‖^2/R^2))
  have hv : 0 < v := Real.exp_pos _
  have heq : ENNReal.ofReal (unit*v) =
      ∫⁻ _ in ball (y-x) R, ENNReal.ofReal (Bulk.heat (R^2) 0 * v) := by
    rw [setLIntegral_const,Brook.ball_mass _ hR,← ENNReal.ofReal_mul (mul_pos h₀ hv).le]
    have hp := Brook.peak_val ht one_pos
    rw [one_mul,Real.sqrt_sq hR.le] at hp
    rw [hp,unit];congr 1;field_simp
  rw [heq,mix]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s:=ball (y-x) R)) le_rfl)
  refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
  rw [mem_ball,dist_eq_norm] at hz
  have hm := Choice.torusNorm_triangle L (y-o) (z-(y-x))
  rw [show y-o+(z-(y-x)) = x-(o-z) by abel] at hm
  have ih : Inside L (4*R) (o-z) x := by unfold Inside at *;linarith
  have hh : ‖z‖ ≤ 2*‖y-x‖ := by linarith [norm_le_norm_sub_add z (y-x)]
  rw [disk,if_pos ih,mul_one,walk,sub_zero]
  apply ENNReal.ofReal_le_ofReal
  rw [heat_zero, Bulk.heat]
  unfold v
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [neg_div,neg_le_neg_iff,div_le_div_iff₀ (by positivity) ht]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
  nlinarith [mul_le_mul_of_nonneg_right h2 ht.le]

end Bulk.Inlet

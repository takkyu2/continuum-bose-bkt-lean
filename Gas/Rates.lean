module

public import BoseGas2D.Definitions

/-! # Quantifier order for a number of choices tending to infinity -/

@[expose] public section
noncomputable section

open Filter Topology
namespace BoseGas2D.Rates

def step (m : ℕ) := (m:ℝ)⁻¹

theorem positive : ∀ᶠ m : ℕ in atTop, 0 < step m := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  unfold step
  positivity

theorem below {x : ℝ} (hx : 0 < x) : ∀ᶠ m : ℕ in atTop, step m ≤ x :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.eventually_le_const hx

theorem gap {j k : ℕ} (hjk : j < k) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, step m ^ k ≤ a * step m ^ j := by
  filter_upwards [positive,below one_pos,below ha] with m hm h1 hx
  have := pow_le_pow_of_le_one hm.le h1 hjk
  rw [pow_succ'] at this
  exact this.trans (mul_le_mul_of_nonneg_right hx (by positivity))

theorem vanishes {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, step m ^ k ≤ a := by
  simpa only [pow_zero,mul_one] using gap hk ha

theorem exponential {c A : ℝ} (hc : 0 < c) (hA : 0 < A) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, A * Real.exp (-(c*m)) ≤ step m ^ k := by
  have h := (isLittleO_pow_exp_pos_mul_atTop (k := k) hc).def (one_div_pos.mpr hA)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop (0:ℕ)] with m hm hm0
  have hp : (0:ℝ) < m := by exact_mod_cast hm0
  simp only [Real.norm_of_nonneg (pow_nonneg hp.le k), Real.norm_of_nonneg (Real.exp_pos _).le] at hm
  rw [step,Real.exp_neg,inv_pow]
  field_simp at hm ⊢
  linarith

theorem beaten {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, Real.exp (-(c*m)) ≤ step m ^ k := by
  simpa only [one_mul] using exponential hc one_pos k

end BoseGas2D.Rates

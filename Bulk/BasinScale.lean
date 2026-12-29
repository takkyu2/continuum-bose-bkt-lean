module

public import Bulk.BasinBudget

/-! # Error bounds in units of the particle number in one ball -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Basin
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet Current
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {f : Space → ℝ} {o p : Space} {L T s t h a b c d ε R x y z : ℝ}
    {n j k m i q N : ℕ} {U V K M : ℝ≥0∞} {Z Y : ℕ → ℝ≥0∞}
variable {B : ℝ≥0∞}

variable {r C D A : ℝ} {H G : ℝ≥0∞}

lemma error_scale (hx : 0 ≤ x) (hD : 0 < D) (hr : 0 < r) (hA : x ≤ A)
    (hC : 3*D*Real.exp (2*A) ≤ C)
    (hh : H*G ≤ ENNReal.ofReal (D*r)) (hm : M ≤ ENNReal.ofReal (D*r)) (U : ℝ≥0∞) :
    H*(G*(fac x*U)) + 2*(M*(fac (2*x)*U)) ≤ ENNReal.ofReal (C*r)*U := by
  rw [← mul_assoc H,← mul_assoc _ (fac x),← mul_assoc M,← mul_assoc (2:ℝ≥0∞),← add_mul]
  refine mul_le_mul_left (le_trans (add_le_add
    (mul_le_mul' hh (fac_le.mpr (show x ≤ 2*A by linarith)))
    (mul_le_mul_right (mul_le_mul' hm (fac_le.mpr (show 2*x ≤ 2*A by linarith))) _)) ?_) _
  rw [fac,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith [mul_le_mul_of_nonneg_right hC hr.le])

lemma price_scale (hD : 0 < D) (hr : 0 < r)
    (hB : B ≤ fac (4*b)) (hK : 2*(D*r) ≤ Real.exp (4*b)) (hb : 1 ≤ b) :
    B*(ENNReal.ofReal (D*r)*fac (-(8*b))) ≤ ENNReal.ofReal (b/2) := by
  refine le_trans (mul_le_mul_left hB _) ?_
  rw [mul_left_comm,fac_mul,show 4*b + -(8*b) = -(4*b) by ring,fac,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  nlinarith [Real.exp_pos (4*b)]

end Bulk.Basin

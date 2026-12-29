module

public import Bulk.InletMix

/-! # A small factor for any duration spent reaching the ball -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inlet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Estuary
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}

def Wide (R t ε : ℝ) := 16*t ≤ R^2 ∧ 16 ≤ (ε*unit)*(R^2/(16*t))

lemma loss (ht : 0 < t) (hε : 0 < ε) (hw : Wide R t ε) (ha : 0 < a) (hat : a ≤ t)
    (hD : 2*R ≤ d) (hR : 0 < R) :
    16 * Real.exp (-(d^2/(8*a))) ≤ ε * (unit * Real.exp (-(d^2/R^2))) := by
  have hk := mul_pos hε unit_pos
  have hp : 0 < d := by linarith
  have hr : R^2/(16*t) + d^2/R^2 ≤ d^2/(8*a) := by
    have h₁ : R^2/(16*t) ≤ d^2/(16*t) := by gcongr;linarith
    have h₂ : d^2/R^2 ≤ d^2/(16*t) := by gcongr;exact hw.1
    refine (add_le_add h₁ h₂).trans ?_
    rw [show d^2/(16*t)+d^2/(16*t) = d^2/(8*t) by ring]
    gcongr
  have he : 16 ≤ (ε*unit)*Real.exp (R^2/(16*t)) :=
    hw.2.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (R^2/(16*t))]) hk.le)
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add,← mul_assoc ε]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hk.le

lemma walk_loss (ht : 0 < t) (hε : 0 < ε) (hw : Wide R t ε) (ha : 0 < a) (hb : 0 < b)
    (hat : a+b=t) (hR : 0 < R) (he : ¬Inside L (4*R) o x) (y z : Space) :
    walk a x y * walk b y z * disk L (2*R) o y ≤
      ENNReal.ofReal ε * mix L R o x * (walk (2*a) x y * walk (2*b) y z) := by
  by_cases hi : Inside L (2*R) o y
  · rw [disk,if_pos hi,mul_one]
    refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right (mix_lower hR hi he) _) _)
    have hu := unit_pos
    have hp := Unfold.heat_nonneg ha (y-x)
    have hp' := Unfold.heat_nonneg (show 0 < 2*a by positivity) (y-x)
    have hq := Unfold.heat_nonneg hb (z-y)
    have hq' := Unfold.heat_nonneg (show 0 < 2*b by positivity) (z-y)
    simp only [walk,← ENNReal.ofReal_mul hp,← ENNReal.ofReal_mul hp',
      ← ENNReal.ofReal_mul hε.le,← ENNReal.ofReal_mul (show 0 ≤ ε*(unit*Real.exp (-(‖y-x‖^2/R^2))) by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h₁ := FreePaths.heat_le_of_far ha (norm_nonneg (y-x)) le_rfl
    have h₂ := FreePaths.heat_le_of_far hb le_rfl (norm_nonneg (z-y))
    norm_num at h₂
    refine (mul_le_mul h₁ h₂ hq (hp.trans h₁)).trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (loss ht hε hw ha (by linarith) (far hi he) hR) (mul_nonneg hp' hq')))
    ring
  simp [disk,hi]

end Bulk.Inlet

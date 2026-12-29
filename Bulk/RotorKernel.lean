module

public import Bulk.RotorPredict
public import Bulk.ShiftSplit

/-! # Total transport between the two ends of a segment -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift
open scoped ENNReal
open Bulk.Cut Bulk.Vector Bulk.Limit Bulk.Block
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}

lemma split_weight (hv : Measurable v) (hT : 0 < T) (m j : ℕ) (hr : 1 ≤ r)
    (f : (Fin n → Fin 3 → ℤ) → ℝ) (A B : Fin n → Space) :
    (∑' g : Move n, armsKernel v L T m j (2*r) A (move L g B) * ENNReal.ofReal (f g.shift)) =
      ∫⁻ y, armsKernel v L T m j r A y * ∑' g : Move n,
        armsKernel v L T m j r y (move L g B) * ENNReal.ofReal (f g.shift) := by
  have hK := IsInvariantKernel.measurable_right (isInvariant_arms hv L hT m j r).measurable A
  have hR (g : Move n) := IsInvariantKernel.measurable_left
    (isInvariant_arms hv L hT m j r).measurable (move L g B)
  have h2 : ∀ g : Move n, Measurable fun y => armsKernel v L T m j r A y *
      (armsKernel v L T m j r y (move L g B) * ENNReal.ofReal (f g.shift)) :=
    fun g => hK.mul ((hR g).mul_const _)
  simp_rw [← ENNReal.tsum_mul_left]
  rw [lintegral_tsum fun g => (h2 g).aemeasurable]
  refine tsum_congr fun g => ?_
  have h3 : Measurable fun y => armsKernel v L T m j r A y *
      armsKernel v L T m j r y (move L g B) := hK.mul (hR g)
  rw [arms_comp hv L hT m j hr hr (show 2*r=r+r by omega) A (move L g B),
    ← lintegral_mul_const _ h3]
  simp_rw [mul_assoc]

end Bulk.Roll

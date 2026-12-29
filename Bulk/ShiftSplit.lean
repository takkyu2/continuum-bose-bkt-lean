-- Includes a generalization of the cut calculation in Bulk.Cut by Dave Goel, Apache-2.0.
module

public import Bulk.ShiftCenter

/-! # Split the weighted diagonal and identify the normalization -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Classical
open scoped ENNReal
open Bulk.Cut

open Bulk.Vector Bulk.Limit Bulk.Block
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}

theorem split_sum (hv : Measurable v) (hT : 0 < T) (m j : ℕ) (hr : 1 ≤ r) (hrj : 2*r ≤ j)
    (f : (Fin n → Fin 3 → ℤ) → ℝ) :
    diagonal v L T m j n f = ∫⁻ A : Fin n → Space,
      ∫⁻ y, armsKernel v L T m j r A y * ∑' g : Move n,
        armsKernel v L T m j (j+1-r) y (move L g A) * ENNReal.ofReal (f g.shift) ∂volume
      ∂cellVol L n := by
  refine lintegral_congr fun A => ?_
  have hK := IsInvariantKernel.measurable_right (isInvariant_arms hv L hT m j r).measurable A
  have hR (g : Move n) := IsInvariantKernel.measurable_left
    (isInvariant_arms hv L hT m j (j+1-r)).measurable (move L g A)
  have h2 : ∀ g : Move n, Measurable fun y => armsKernel v L T m j r A y *
      (armsKernel v L T m j (j+1-r) y (move L g A) * ENNReal.ofReal (f g.shift)) :=
    fun g => hK.mul ((hR g).mul_const _)
  simp_rw [← ENNReal.tsum_mul_left]
  rw [lintegral_tsum fun g => (h2 g).aemeasurable]
  refine tsum_congr fun g => ?_
  have h3 : Measurable fun y => armsKernel v L T m j r A y *
      armsKernel v L T m j (j+1-r) y (move L g A) := hK.mul (hR g)
  rw [arms_comp hv L hT m j hr (show 1 ≤ j + 1 - r by omega) (by omega) A (move L g A),
    ← lintegral_mul_const _ h3]
  simp_rw [mul_assoc]

open scoped Nat in
theorem normalizer (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (m n j : ℕ)
    (hr : 1 ≤ r) (hrj : 2*r ≤ j) :
    diagonal v L T m j n (fun _ => 1) = (n ! : ℝ≥0∞) * gridPart v L T m j n := by
  rw [gridPart_eq_cut hv hL hT m n j r hr hrj,split_sum hv.measurable hT m j hr hrj]
  refine lintegral_congr fun A => ?_
  simpa using (lintegral_rest hv.measurable hT m j r hr hrj
    (D:=fun _ => 1) measurable_const A).symm

end Bulk.RelayShift

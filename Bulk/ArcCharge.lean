module

public import Bulk.ArcDistances
public import Bulk.ArcRow
public import BoseGas2D.Gas.LoopGasSplit

/-! # Relative cost of two marked legs at a common time within the period -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Arc
open MeasureTheory Set Filter Topology Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {k j m n i B : ℕ} {L T h I D x y ε η q z : ℝ}
open BoseGas2D.Gas (links)
open BoseGas2D.Gas.LoopBounds (blockKernel)
open Bulk.LoopBounds

lemma heat_above (hL : 0 < L) (hl : Near L B) (hi : 1 ≤ i) (hi' : i ≤ B) :
    pheat L i 0 ≤ ENNReal.ofReal (2*vacuum i) := by
  have hi₁ : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
  rw [← ENNReal.ofReal_toReal (pheat_ne_top hL hi₁ 0)]
  exact ENNReal.ofReal_le_ofReal (hl i hi hi')

lemma heat_below (L : ℝ) (k : ℕ) : ENNReal.ofReal (vacuum k) ≤ pheat L k 0 :=
  le_pheat_zero

lemma charged_lt (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (ht : j*h+h = 1)
    (hl : Near L k) {a b : Fin k} (hab : a < b) (i : Fin (j+1)) :
    (∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w *
        pairValue v L (w b i - w a i) ∂(Measure.pi fun _ => cellLegs L j)) ≤
      ENNReal.ofReal (L^3) * (pheat L k 0 * ENNReal.ofReal (charge v a b)) := by
  let d := b.val - a.val
  let u := k-d
  have hd : 1 ≤ d := by unfold d; omega
  have hu : 1 ≤ u := by unfold u d; omega
  have he : d+u = k := by unfold u d; omega
  have hpos := strength_nn v
  have ha := vacuum_pos hd
  have hb := vacuum_pos hu
  refine (distances hv hL hh ht a b hab i).trans (mul_le_mul_right ?_ _)
  refine le_trans (mul_le_mul_left (mul_le_mul' (heat_above hL hl hd (by omega))
    (heat_above hL hl hu (by omega))) _) ?_
  refine le_trans ?_ (mul_le_mul_left (heat_below L k) _)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (vac_nn _)]
  apply ENNReal.ofReal_le_ofReal
  rw [charge,(sub_vals hab).1,(sub_vals hab).2,add_comm (vacuum _),← mul_assoc (vacuum _)]
  exact mul_le_mul_of_nonneg_right (product hd hu he) hpos

lemma charged (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (ht : j*h+h = 1)
    (hl : Near L k) {a b : Fin k} (hab : a ≠ b) (i : Fin (j+1)) :
    (∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w *
        pairValue v L (w a i - w b i) ∂(Measure.pi fun _ => cellLegs L j)) ≤
      ENNReal.ofReal (L^3) * (pheat L k 0 * ENNReal.ofReal (charge v a b)) := by
  rcases lt_or_gt_of_ne hab with h' | h'
  · have he (x y : Space) : pairValue v L (x-y) = pairValue v L (y-x) := by
      rw [← pairValue_neg, neg_sub]
    simp_rw [show ∀ w : Fin k → Fin (j+1) → Space,
      pairValue v L (w a i - w b i) = pairValue v L (w b i - w a i) from fun w => he _ _]
    exact charged_lt hv hL hh ht hl h' i
  rw [charge_swap]
  exact charged_lt hv hL hh ht hl h' i

end Bulk.Arc

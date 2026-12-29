module

public import Bulk.BathCost
public import BoseGas2D.Gas.LoopGasSplit

/-! # Average on a ring with the two exact free factors -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bath
open MeasureTheory Set Filter Topology Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {k j m n i B : ℕ} {L T h I D x y ε η q z : ℝ}
open Finset
open BoseGas2D.Gas (links)
open BoseGas2D.Gas.LoopBounds (blockKernel)
open Bulk.LoopBounds

lemma fee_swap {a b : Fin k} (hab : a < b) : fee L I b a = fee L I a b := by
  obtain ⟨h₁,h₂⟩ := Arc.sub_vals hab
  unfold fee
  rw [h₁,h₂,show k-(k-(b.val-a.val)) = b.val-a.val by omega,mul_comm (atHeat L _)]

lemma charged_lt (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (ht : j*h+h = 1)
    {a b : Fin k} (hab : a < b) (i : Fin (j+1)) :
    (∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w *
        pairValue v L (w b i - w a i) ∂(Measure.pi fun _ => cellLegs L j)) ≤
      ENNReal.ofReal (L^3) * (pheat L k 0 * ENNReal.ofReal (fee L (strength v) a b)) := by
  let d := b.val - a.val
  let u := k-d
  have hd : 1 ≤ d := by unfold d; omega
  have hu : 1 ≤ u := by unfold u d; omega
  have he : d+u = k := by unfold u d; omega
  have hpos := strength_nn v
  have hk := vacuum_pos (k:=k) (by omega)
  have ha : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hb : 0 < (u:ℝ) := Nat.cast_pos.mpr hu
  refine (Arc.distances hv hL hh ht a b hab i).trans (mul_le_mul_right ?_ _)
  refine le_trans ?_ (mul_le_mul_left (Arc.heat_below L k) _)
  rw [← ENNReal.ofReal_toReal (pheat_ne_top hL ha 0),
    ← ENNReal.ofReal_toReal (pheat_ne_top hL hb 0)]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hk.le]
  apply le_of_eq
  apply congrArg ENNReal.ofReal
  rw [fee,(Arc.sub_vals hab).1]
  change torus L d * torus L u * strength v =
    vacuum k * (atHeat L d * atHeat L u / vacuum k * strength v)
  rw [atHeat,atHeat,if_neg (by omega : d ≠ 0),if_neg (by omega : u ≠ 0)]
  field_simp

lemma charged (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (ht : j*h+h = 1)
    {a b : Fin k} (hab : a ≠ b) (i : Fin (j+1)) :
    (∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w *
        pairValue v L (w a i - w b i) ∂(Measure.pi fun _ => cellLegs L j)) ≤
      ENNReal.ofReal (L^3) * (pheat L k 0 * ENNReal.ofReal (fee L (strength v) a b)) := by
  rcases lt_or_gt_of_ne hab with h' | h'
  · have he (x y : Space) : pairValue v L (x-y) = pairValue v L (y-x) := by
      rw [← pairValue_neg, neg_sub]
    simp_rw [show ∀ w : Fin k → Fin (j+1) → Space,
      pairValue v L (w a i - w b i) = pairValue v L (w b i - w a i) from fun w => he _ _]
    exact charged_lt hv hL hh ht h' i
  rw [fee_swap h']
  exact charged_lt hv hL hh ht h' i

end Bulk.Bath

-- Portions adapted from BoseGas2D.Gas.GridLowerAssembly by Dave Goel, copyright 2026, Apache-2.0.
-- Modified to estimate arbitrary admissible winding functions on disjoint intervals.
module

public import Bulk.SheetProbe
public import Bulk.SheetTrace
public import Gas.AngularCut
import BoseGas2D.Gas.GridLowerMeasurable

/-! # Planar extraction on an arbitrary time grid -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open MeasureTheory GridLower Planar Phase
open scoped ENNReal Nat

variable {v : ℝ → ℝ≥0∞} {k : ℕ} [NeZero k] {s T r₀ ν α q₁ p q : ℝ}
  {m n j j' M K₁ M₁ t b u : ℕ}

set_option maxHeartbeats 600000 in
theorem grid (hv : IsRepulsive v) (hs : 1 ≤ s) (hT : 0 < T) (hj : 2 * (j' + 1) ≤ j)
    (ht : 1 ≤ t) (hJ : 2 * (t * (j' + 1)) ≤ j)
    (hmask : Adequate k M p q) (hu : 1 ≤ u) (hπ : 63/64 ≤ Bulk.RelayShift.factor b u)
    {w : Finset (Vertex k) → (Fin (n + 1) → Plane) → (Fin (n + 1) → Plane) → ℝ≥0∞}
    (hw : IsExtraction v k s (1 / T / (j + 1)) r₀ ν α q₁ p m j' n (M * (2*b)) K₁ M₁ w)
    (hrare : ∀ U : Finset (Vertex k), gridMean v (k * s) T m (fun w : Legs (n + 1) j =>
      flagBound v k s (1 / T / (j + 1)) r₀ ν α q₁ m K₁ M₁ U (fun i => firstArm hj (w i))
        (fun i => secondArm hj (w i)) fun i => secondAnchor hj (w i)) ≤ ENNReal.ofReal (q ^ U.card))
    (z : Plane) (hz : z 0 ≠ 0) {f : ℝ → ℝ} (hf : Bulk.Roll.Cost (pad z) (((t+1)/2)*u) f) :
    ENNReal.ofReal (1/2:ℝ) * diagonal v (k*s) T m j (n+1) (fun _ => 1) ≤
      diagonal v (k*s) T m j (n+1) (fun w => f (projected z w)) := by
  have hs0 : 0 < s := by linarith
  have hL : 0 < (k : ℝ) * s := mul_pos (by exact_mod_cast NeZero.pos k) hs0
  let W (F : Finset (Vertex k)) := restMean v (k * s) T m j (j' + 1) (w F)
  have htot : ∑ F, W F = ((n + 1)! : ℝ≥0∞) * gridPart v (k * s) T m j (n + 1) :=
    sum_restMean hv hL hT hj Finset.univ hw.measurable hw.total
  have hfin : ∑ F, W F ≠ ⊤ := by
    rw [htot]
    exact gridPart_ne_top hv.measurable hL hT m j (n + 1)
  have hflags : ∀ U : Finset (Vertex k),
      ∑ F with U ⊆ F, W F ≤ ENNReal.ofReal (q ^ U.card) * ∑ F, W F := by
    intro U
    rw [htot]
    exact sum_restMean_le hv hL hT hj _ hw.measurable
      (measurable_flagBound_prod hv.measurable k s (1 / T / (j + 1)) r₀ ν α q₁ m K₁ M₁ U)
      (fun A B => hw.flags A B U) (hrare U)
  let cost (F : Finset (Vertex k)) := ENNReal.ofReal (worstMean p F (fee M z))
  let H := fun A B => ∑ F, w F A B * cost F
  have hH : Measurable (Function.uncurry H) :=
    Finset.measurable_fun_sum _ fun F _ => (hw.measurable F).mul_const _
  have he (A B : Fin (n+1) → Plane) :
      ∑ F, w F A B = armsKernel v (k*s) T m j (2*(j'+1)) A B := by
    rw [hw.total,arms_comp hv.measurable (k*s) hT m j (k := j'+1) (l := j'+1)
      (by omega) (by omega) (two_mul _)]
    rfl
  refine time_grid hv.measurable hL hT (r:=j'+1) (by omega) ht (by rwa [mul_left_comm])
    z hz hu hH ?_ ?_ hf
  · have ht' : restMean v (k*s) T m j (j'+1) (armsKernel (n := n+1) v (k*s) T m j (2*(j'+1))) =
        ∑ F, W F := by
      unfold W
      rw [← restMean_sum hv.measurable Finset.univ hw.measurable]
      simp_rw [he]
    have hcost : restMean v (k*s) T m j (j'+1) H = ∑ F, W F * cost F := by
      unfold H
      rw [restMean_sum hv.measurable Finset.univ (w := fun F A B => w F A B * cost F)
        (fun F => (hw.measurable F).mul_const _)]
      exact Finset.sum_congr rfl fun F _ => restMean_mul_const ENNReal.ofReal_ne_top
    rw [ht',hcost]
    exact hmask W hfin hflags z
  · intro p' hp A B g hg hgi
    refine (hw.variance A B (probe M hp hπ) (fun y => g y - level z (k*s) A)
      (hg.sub_const _) (fun y σ v => by rw [hgi])).trans_eq ?_
    refine lintegral_congr fun y => ?_
    simp only [Test.score,Test.route,Test.coord,probe,level,
      Finset.sum_const_zero,add_zero,sub_sub_sub_cancel_right]
    rfl

end BoseGas2D.Gas.Sheet

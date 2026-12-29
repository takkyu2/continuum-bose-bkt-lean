-- Portions adapted from BoseGas2D.Gas.GridLowerAssembly by Dave Goel, copyright 2026, Apache-2.0.
-- Modified to estimate a phase at nonzero twist on disjoint intervals.
module

public import Gas.Counting
public import Gas.MaskBound
public import BoseGas2D.Gas.GridLowerAssembly
import BoseGas2D.Gas.GridLowerMeasurable

/-! # Finite twists at fixed scales -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Phase

open GridLower Planar

variable {v : ℝ → ℝ≥0∞} {k : ℕ} [NeZero k] {s T r₀ ν α q₁ p q δ : ℝ}
  {m n j j' M K₁ M₁ t b : ℕ}

set_option maxHeartbeats 600000 in
theorem grid (hv : IsRepulsive v) (hs : 1 ≤ s) (hT : 0 < T) (hj : 2 * (j' + 1) ≤ j)
    (ht : 1 ≤ t) (hJ : 2 * (t * (j' + 1)) ≤ j)
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (hp : 0 ≤ p) (hmask : MaskBound k M p q δ)
    {w : Finset (Vertex k) → (Fin (n + 1) → Plane) → (Fin (n + 1) → Plane) → ℝ≥0∞}
    (hw : IsExtraction v k s (1 / T / (j + 1)) r₀ ν α q₁ p m j' n (M * b) K₁ M₁ w)
    (hrare : ∀ U : Finset (Vertex k), gridMean v (k * s) T m (fun w : Legs (n + 1) j =>
      flagBound v k s (1 / T / (j + 1)) r₀ ν α q₁ m K₁ M₁ U (fun i => firstArm hj (w i))
        (fun i => secondArm hj (w i)) fun i => secondAnchor hj (w i)) ≤ ENNReal.ofReal (q ^ U.card))
    (z : Plane) (hz : |z 0| ≤ 1/2) :
    diagonal v (k*s) T m j (n+1) (fun _ => 1) ≤ diagonal v (k*s) T m j (n+1) (tariff z) +
      ENNReal.ofReal (δ+(1-δ)*(rate z^b)^t) * diagonal v (k*s) T m j (n+1) (fun _ => 1) := by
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
  let cost (F : Finset (Vertex k)) := ENNReal.ofReal (worstMean p F (charge M b z))
  let H := fun A B => ∑ F, w F A B * cost F
  have hH : Measurable (Function.uncurry H) :=
    Finset.measurable_fun_sum _ fun F _ => (hw.measurable F).mul_const _
  have he (A B : Fin (n+1) → Plane) :
      ∑ F, w F A B = armsKernel v (k*s) T m j (2*(j'+1)) A B := by
    rw [hw.total,arms_comp hv.measurable (k*s) hT m j (k := j'+1) (l := j'+1)
      (by omega) (by omega) (two_mul _)]
    rfl
  obtain ⟨ha,ha1⟩ := rate_bounds hz
  refine many hv.measurable hL hT (r := j'+1) (by omega) ht (by rwa [mul_left_comm])
    z (pow_nonneg ha b) (pow_le_one₀ ha ha1) hd hd1 hH ?_ ?_ ?_
  · intro A B
    rw [← he,Finset.mul_sum]
    refine Finset.sum_le_sum fun F _ => ?_
    rw [mul_comm (ENNReal.ofReal _)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (cap hp F M b hz)) _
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
    exact hmask W hfin hflags z hz b
  · intro A B g hg hgi
    refine (hw.variance A B (angular M b z hz) g hg hgi).trans_eq ?_
    refine lintegral_congr fun y => ?_
    simp only [Test.score,Test.route,Test.coord,angular,level,
      Finset.sum_const_zero,add_zero]
    rfl

end BoseGas2D.Gas.Phase

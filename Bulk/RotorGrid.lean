-- Portions adapted from Bulk.GridLowerAssembly by Dave Goel, copyright 2026, Apache-2.0.
-- Modified to combine vector winding probabilities on disjoint intervals.
module

public import Bulk.TwistCounting
public import Bulk.RotorExtract
public import Bulk.RotorTrace
public import Bulk.RotorMixture
public import Bulk.GridLowerAssembly
import Bulk.GridLowerMeasurable

/-! # A lower bound with a trial count proportional to density times inverse temperature -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal Nat

namespace Bulk.Roll

open GridLower Bulk.Cubic Bulk.Vector Bulk.Cut Batch RelayShift

variable {v : Space → ℝ≥0∞} {k : ℕ} [NeZero k] {s T r₀ ν α q₁ p q δ : ℝ}
  {m n j j' M K₁ M₁ t b : ℕ}

set_option maxHeartbeats 600000 in
theorem rotor_grid (hv : IsRepulsive v) (hs : 1 ≤ s) (hT : 0 < T) (hj : 2 * (j' + 1) ≤ j)
    (ht : 1 ≤ t) (hJ : 2 * (t * (j' + 1)) ≤ j)
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (hp : 0 ≤ p)
    (hb : 1 ≤ b) (herr : (t:ℝ)*(4*b*δ) ≤ 1/2) (hmask : Protected k M p q δ)
    {w : Finset (Vertex k) → (Fin (n + 1) → Space) → (Fin (n + 1) → Space) → ℝ≥0∞}
    (hw : Bundle v k s (1 / T / (j + 1)) r₀ ν α q₁ p m j' n M b K₁ M₁ w)
    (hrare : ∀ U : Finset (Vertex k), gridMean v (k * s) T m (fun w : Legs (n + 1) j =>
      flagBound v k s (1 / T / (j + 1)) r₀ ν α q₁ m K₁ M₁ U (fun i => firstArm hj (w i))
        (fun i => secondArm hj (w i)) fun i => secondAnchor hj (w i)) ≤ ENNReal.ofReal (q ^ U.card))
    (z : Space) (hz : Function.Injective (code z))
    {u : ℕ} (hu : 1 ≤ u) (hf : 1-δ ≤ factor (k/6) u) {f : ℝ → ℝ}
    (hcost : Cost z (t*(u*b)) f) :
    ENNReal.ofReal (1/2:ℝ) * diagonal v (k*s) T m j (n+1) (fun _ => 1) ≤
      diagonal v (k*s) T m j (n+1) (fun x => f (projected z x)) := by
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
  let cost (F : Finset (Vertex k)) := ENNReal.ofReal ((floorMass M u p (1-δ) z F)^b)
  let H := fun A B => ∑ F, w F A B * cost F
  have hH : Measurable (Function.uncurry H) :=
    Finset.measurable_fun_sum _ fun F _ => (hw.measurable F).mul_const _
  have he (A B : Fin (n+1) → Space) :
      ∑ F, w F A B = armsKernel v (k*s) T m j (2*(j'+1)) A B := by
    rw [hw.total,arms_comp hv.measurable (k*s) hT m j (k := j'+1) (l := j'+1)
      (by omega) (by omega) (two_mul _)]
    rfl
  have hl : 4*b*δ ≤ 1 := by
    have h1 : 1 ≤ (t:ℝ) := by exact_mod_cast ht
    linarith [le_mul_of_one_le_left (show (0:ℝ) ≤ 4*b*δ by positivity) h1]
  refine time_grid hv.measurable hL hT (r := j'+1) (by omega) ht (by rwa [mul_left_comm])
    z (by positivity) hl herr hH ?_ ?_ hcost
  · have ht' : restMean v (k*s) T m j (j'+1) (armsKernel (n := n+1) v (k*s) T m j (2*(j'+1))) =
        ∑ F, W F := by
      unfold W
      rw [← restMean_sum hv.measurable Finset.univ hw.measurable]
      simp_rw [he]
    have hprice : restMean v (k*s) T m j (j'+1) H = ∑ F, W F * cost F := by
      unfold H
      rw [restMean_sum hv.measurable Finset.univ (w := fun F A B => w F A B * cost F)
        (fun F => (hw.measurable F).mul_const _)]
      exact Finset.sum_congr rfl fun F _ => restMean_mul_const ENNReal.ofReal_ne_top
    rw [ht',hprice]
    exact hmask W hfin hflags z u b hf
  · intro p' hf' A B g hg hgi
    have hc : H A B ≤ armsKernel v (k*s) T m j (2*(j'+1)) A B := by
      rw [← he]
      refine Finset.sum_le_sum fun F _ => ?_
      have h0 := floor_nn hp (sub_nonneg.mpr hd1) M u z F
      have h1 := floor_cap hp (sub_nonneg.mpr hd1) (by linarith) M u z F
      have h2 : floorMass M u p (1-δ) z F ^ b ≤ 1 := pow_le_one₀ h0 h1
      exact mul_le_of_le_one_right' (by simpa [cost] using h2)
    have hd' : Density (cutDensity v (k*s) (1 / T / (j+1)) m j' A B) := by
      refine ⟨measurable_cutDensity hv.measurable _ _ _ _ (A:=fun _ => A) (b:=fun _ => B)
        measurable_const measurable_const measurable_id,?_⟩
      rw [← hw.total,he]
      exact ENNReal.ofReal_ne_top
    exact (hw.variance A B z u (1-δ) hz hu (sub_nonneg.mpr hd1)).pay hL hz (Nat.mul_pos hu hb)
      hd' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc) hf' hg hgi

end Bulk.Roll

-- Adapts the flag integration in Bulk.GridLowerAssembly by Dave Goel, Apache-2.0.
module

public import Bulk.ShiftBridge
public import Bulk.ShiftMask
public import Bulk.GridLowerAssembly
public import Bulk.GridLowerMeasurable

/-! # The diagonal cost bound before taking the continuum limit -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Classical
open scoped ENNReal
open Bulk.Cut

open GridLower Bulk.Cubic
open Bulk.Vector
open scoped Nat

variable {v : Space → ℝ≥0∞} {k : ℕ} [NeZero k] {s T r₀ ν α q₁ p q D J : ℝ}
  {m n j j' M K₁ M₁ u : ℕ}

set_option maxHeartbeats 600000 in
theorem priced_grid (hv : IsRepulsive v) (hs : 1 ≤ s) (hT : 0 < T) (hj : 2 * (j' + 1) ≤ j)
    (hmask : Mix k M p q) (hu : 1/2 ≤ factor (k/6) (2*u))
    {w : Finset (Vertex k) → (Fin (n + 1) → Space) → (Fin (n + 1) → Space) → ℝ≥0∞}
    (hw : IsExtraction v k s (1 / T / (j + 1)) r₀ ν α q₁ p m j' n M K₁ M₁ w)
    (hrare : ∀ U : Finset (Vertex k), gridMean v (k * s) T m (fun w : Legs (n + 1) j =>
      flagBound v k s (1 / T / (j + 1)) r₀ ν α q₁ m K₁ M₁ U (fun i => firstArm hj (w i))
        (fun i => secondArm hj (w i)) fun i => secondAnchor hj (w i)) ≤ ENNReal.ofReal (q ^ U.card))
    {z : Space} (hz : Function.Injective (code z)) {t : Fin 3 → ℤ} (ht : t ≠ 0)
    (h : Plan t D J u) :
    ENNReal.ofReal (share/2) * diagonal v (k*s) T m j (n+1) (fun _ => 1) ≤
      diagonal v (k*s) T m j (n+1) (fun a => price z t D J (projected z a)) := by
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
  let cost (F : Finset (Vertex k)) := ENNReal.ofReal (worstMean p F (budget M (2*u) z))
  let H := fun A B => ∑ F, w F A B * cost F
  have hcost : restMean v (k*s) T m j (j'+1) H = ∑ F, W F * cost F := by
    unfold H
    rw [restMean_sum hv.measurable Finset.univ (w := fun F A B => w F A B * cost F)
      (fun F => (hw.measurable F).mul_const _)]
    exact Finset.sum_congr rfl fun F _ => restMean_mul_const ENNReal.ofReal_ne_top
  rw [normalizer hv hL hT m _ j (r:=j'+1) (by omega) hj,← htot]
  apply (hmask W hfin hflags z (2*u) hu).trans
  change ∑ F, W F * cost F ≤ _
  rw [← hcost]
  refine cost_diagonal hv.measurable hL hT (by omega) hj z price_meas ?_
  intro A B g hg hgi
  refine (hw.variance A B (ticket M hz ht h) g hg hgi).trans_eq ?_
  refine lintegral_congr fun y => ?_
  simp only [Test.score,Test.route,Test.coord,ticket,level,Finset.sum_const_zero,add_zero]
  rfl

end Bulk.RelayShift

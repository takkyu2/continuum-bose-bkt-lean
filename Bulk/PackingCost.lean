module

public import Bulk.PackingBridge
public import Bulk.PackingContact

/-! # Summing conditional pair costs at a positive time -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

def cost (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (x y : Space) :=
  (min (pairValue v L (x-y)) m).toReal

lemma cost_nn (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (x y : Space) :
    0 ≤ cost v L m x y := ENNReal.toReal_nonneg

lemma cost_le (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (x y : Space) :
    ENNReal.ofReal (cost v L m x y) ≤ pairValue v L (y-x) := by
  rw [← pairValue_neg v L (y-x),neg_sub]
  exact ENNReal.ofReal_toReal_le.trans (min_le_left _ _)

lemma cost_int (hv : Measurable v) (L : ℝ) (m : ℕ) (x : Space) (k : Fin (j+1))
    (μ : Measure (Trace j)) [IsProbabilityMeasure μ] :
    Integrable (fun w => cost v L m x (w k)) μ := by
  have hm : Measurable (fun w : Trace j => cost v L m x (w k)) :=
    (((measurable_pairValue hv L).comp (by fun_prop)).min measurable_const).ennreal_toReal
  refine (integrable_const (m:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs,abs_of_nonneg (cost_nn _ _ _ _ _)]
  exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top m) (min_le_right _ (m:ℝ≥0∞))).trans_eq
    (by simp)

def payment (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (x : Space)
    (l : Fin j) (μ : Measure (Trace j)) := ∫ w, cost v L m x (w l.succ) ∂μ

lemma Bridge.pays (hv : IsRepulsive v) (L : ℝ) (m : ℕ) (x : Space)
    (l : Fin j) {μ : Measure (Trace j)} [IsProbabilityMeasure μ] (hb : Bridge h B a z μ) :
    ENNReal.ofReal (payment v L m x l μ) ≤ ENNReal.ofReal (boost B) *
      spread v L (span h l) (tip h l a z) x := by
  unfold payment
  rw [ofReal_integral_eq_lintegral_ofReal (cost_int hv.measurable L m x l.succ μ)
    (Filter.Eventually.of_forall fun w => cost_nn _ _ _ _ _)]
  refine le_trans ?_ (hb.point l (φ:=fun y => pairValue v L (y-x))
    ((measurable_pairValue hv.measurable L).comp (by fun_prop)))
  exact lintegral_mono fun w => cost_le v L m x (w l.succ)

lemma pay_sum (hv : IsRepulsive v) (hL : 2 < L) (hh : 0 < h) (hr : 0 < r)
    (l : Fin j) (htr : r ≤ √(span h l)) (hr1 : r ≤ 1) (hrζ : 2*r ≤ ζ)
    (S : Finset ι) (a z : ι → Space) (μ : ι → Measure (Trace j)) [∀ i, IsProbabilityMeasure (μ i)]
    (hsep : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → ζ < torusNorm L (tip h l (a i) (z i) - tip h l (a k) (z k)))
    (hb : ∀ i, Bridge h B (a i) (z i) (μ i)) (m : ℕ) (x : Space) :
    ∑ i ∈ S, payment v L m x l (μ i) ≤ boost B * (K/r^3 * strength v) := by
  have hk := K_pos
  have hb0 := boost_pos B
  have hi := strength_nn v
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ boost B * (K/r^3 * strength v))).mp
  have hp (i) : 0 ≤ payment v L m x l (μ i) := integral_nonneg fun w => cost_nn _ _ _ _ _
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),
    ENNReal.ofReal_mul hb0.le]
  refine le_trans (Finset.sum_le_sum fun i _ => (hb i).pays hv L m x l) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul' le_rfl (spread_sum hv hL (span_pos hh l) hr htr hr1 hrζ
    (fun i => tip h l (a i) (z i)) S hsep x)

end Bulk.Packing

module

public import Bulk.BeaconCount
public import Bulk.CountBoundMean
public import Bulk.Slab

/-! # A uniform-integrability estimate for the occupancy of a rare box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Glow
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D : ℝ}


open CountBound

lemma constant (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (m n j : ℕ) {u : ℝ≥0∞} (hu : u ≠ ∞) :
    gridMean v L T m (fun _ : Legs n j => u) = u := by
  simpa only [mul_one,gridMean_one hv hL hT] using
    gridMean_const_mul (v:=v) (L:=L) (T:=T) (m:=m) hu (fun _ : Legs n j => 1)

def tolerance (D δ : ℝ) := δ^2/(4*D)

lemma occupancy (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    {F : Legs n j → ℝ} {E : Legs n j → Prop} [DecidablePred E]
    (hF : Measurable F) (hD : 0 < D) (hδ : 0 < δ) (hμ : 0 < μ)
    (hm : gridMean v L T m (fun w => ENNReal.ofReal (F w ^ 2)) ≤ ENNReal.ofReal (D*μ^2))
    (he : gridMean v L T m (fun w => if E w then 1 else 0) ≤ ENNReal.ofReal (tolerance D δ)) :
    gridMean v L T m (fun w => ENNReal.ofReal (if E w then F w else 0)) ≤ ENNReal.ofReal (δ*μ) := by
  let a := δ/(2*D*μ)
  let b := 2*D*μ/δ
  have ha : 0 < a := by unfold a;positivity
  have hb : 0 < b := by unfold b;positivity
  have h1 (w : Legs n j) :
      ENNReal.ofReal (if E w then F w else 0) ≤
        ENNReal.ofReal a * ENNReal.ofReal (F w ^ 2) + ENNReal.ofReal b * (if E w then 1 else 0) := by
    by_cases h : E w
    · rw [ite_eq_left h,ite_eq_left h,mul_one,← ENNReal.ofReal_mul ha.le,
        ← ENNReal.ofReal_add (by positivity) hb.le]
      apply ENNReal.ofReal_le_ofReal
      apply le_of_mul_le_mul_left _ ha
      have hx : a*b = 1 := by unfold a b;field_simp
      linarith only [sq_nonneg (a*F w - 1/2),hx]
    simp [h]
  refine le_trans (gridMean_mono h1) ?_
  have hf : Measurable fun w => ENNReal.ofReal a * ENNReal.ofReal (F w ^ 2) := by fun_prop
  rw [gridMean_add hv hL hT hf,gridMean_const_mul ENNReal.ofReal_ne_top,
    gridMean_const_mul ENNReal.ofReal_ne_top]
  refine (add_le_add (mul_le_mul_right hm _) (mul_le_mul_right he _)).trans ?_
  rw [← ENNReal.ofReal_mul ha.le,← ENNReal.ofReal_mul hb.le,
    ← ENNReal.ofReal_add (by positivity) (by unfold tolerance;positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold a b tolerance
  field_simp
  linarith

end Bulk.Glow

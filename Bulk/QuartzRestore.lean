module

public import Bulk.IrisHigh

/-! # From an inverse-volume exceptional probability to a relative yield estimate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Quartz
open MeasureTheory Set Classical Block Route Survive Turn Turn.Beacon
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D B : ℝ}
open Cut Limit
open scoped Nat


variable {Z U P y : ℝ≥0∞} {V : ℝ}

lemma remove (hV : 0 < V) (hp : 0 < p) (hl : p ≤ δ)
    (hz : Z ≤ U * ENNReal.ofReal (p/4*V)) (hy : y ≤ ENNReal.ofReal (4/V)) :
    Z * y ≤ U * ENNReal.ofReal δ := by
  refine (mul_le_mul' hz hy).trans ?_
  rw [mul_assoc,← ENNReal.ofReal_mul (by positivity),show p/4*V*(4/V) = p by field_simp]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hl) _

lemma restore (hδ : 0 < δ) (hd : δ ≤ 1/100) (ha : 0 ≤ α) (hu : U ≠ ⊤)
    (h : U * ENNReal.ofReal (Iris.face α δ n) ≤ P + Z*y * ENNReal.ofReal (Iris.face α δ n))
    (he : Z*y ≤ U * ENNReal.ofReal δ) :
    U * ENNReal.ofReal ((1-6*δ)*(n*α)) ≤ P := by
  apply (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hu (ENNReal.ofReal_ne_top (r:=δ)))
    (ENNReal.ofReal_ne_top (r:=Iris.face α δ n)))).mp
  refine le_trans ?_ (h.trans (add_le_add le_rfl (mul_le_mul_left he _)))
  rw [mul_assoc,← mul_add,← ENNReal.ofReal_mul hδ.le,
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by positivity))
      (mul_nonneg hδ.le (by unfold Iris.face;exact mul_nonneg (by linarith) (by positivity)))]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  unfold Iris.face
  linarith only [mul_nonneg (sq_nonneg δ) (by positivity : 0 ≤ n*α)]

end Bulk.Quartz

module

public import Bulk.BeaconCoeff

/-! # Cancel the common partition mass in the comparison -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn.Beacon
open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J b m k N : ℕ} {X : Par} {p q ε η D H r : ℝ}


variable {a d c t l g z y : ℝ} {Z P : ℝ≥0∞}

lemma cancel_const (hZ : Z ≠ ∞) {c A B : ℝ≥0∞} (hc : c ≠ ∞)
    (h : A + c*Z ≤ B + c*Z) : A ≤ B :=
  (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top hc hZ)).mp h

lemma solve (ha : 0 < a) (hd : 0 ≤ d) (hc : 0 ≤ c) (ht : 0 ≤ t) (hl : 0 ≤ l) (hg : 0 ≤ g)
    (hz : 0 ≤ z) (hZ : Z ≠ ∞) (he : a*z + d + c + t*l ≤ g*y)
    (hh : ENNReal.ofReal g * (Z * ENNReal.ofReal y) ≤
      ENNReal.ofReal a * P + ENNReal.ofReal d * Z + ENNReal.ofReal c * Z +
        ENNReal.ofReal t * (Z * ENNReal.ofReal l)) :
    Z * ENNReal.ofReal z ≤ P := by
  have h₁ := mul_le_mul_left (ENNReal.ofReal_le_ofReal he) Z
  have h₂ : 0 ≤ a*z := mul_nonneg ha.le hz
  rw [ENNReal.ofReal_add (add_nonneg (add_nonneg h₂ hd) hc) (mul_nonneg ht hl),
    ENNReal.ofReal_add (add_nonneg h₂ hd) hc,ENNReal.ofReal_add h₂ hd,
    ENNReal.ofReal_mul ha.le,ENNReal.ofReal_mul ht,ENNReal.ofReal_mul hg,
    add_mul,add_mul,add_mul,mul_assoc (ENNReal.ofReal g),mul_comm (ENNReal.ofReal y) Z,
    mul_assoc (ENNReal.ofReal a),mul_comm (ENNReal.ofReal z) Z,mul_assoc (ENNReal.ofReal t),
    mul_comm (ENNReal.ofReal l) Z] at h₁
  have h₃ := h₁.trans hh
  rw [show ENNReal.ofReal t * (Z * ENNReal.ofReal l) =
    ENNReal.ofReal t * ENNReal.ofReal l * Z by ring] at h₃
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top).mp
  exact cancel_const hZ ENNReal.ofReal_ne_top (cancel_const hZ ENNReal.ofReal_ne_top
    (cancel_const hZ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h₃))

variable {R : Setting} [NeZero X.N] {f : Data n X.N}

lemma Fits.lower (h : Fits X R H j) (ha : 0 < X.α) (hp : (R.b:ℝ)^6 * (2*R.p) ≤ 1/2)
    (hz : 0 ≤ z) (hZ : Z ≠ ∞) (he : Enough X R n z y)
    (hf : Estimate X R f) (hm : ∑ π, f π (.flags ∅) = Z)
    (hr : ∀ V, ∑ π, f π (.flags V) ≤ Z * ENNReal.ofReal (R.p^V.card))
    (hy : Z * ENNReal.ofReal y ≤ ∑ π, f π .count)
    (hpairs : ∀ π, f π .pairs ≤ f π (.flags ∅) * ENNReal.ofReal (pairCost X π)) :
    Z * ENNReal.ofReal z ≤ ∑ π, f π (.flags ∅) * ENNReal.ofReal (same π) := by
  have h₀ := h.good.pos
  have h₁ := h.mass
  have h₂ := h.price
  have h₃ := sub_nonneg.mpr h.le
  refine solve (a:=slope X) (d:=offset X n) (c:=cost X R) (t:=factor X R) (l:=discard R)
    (g:=gain X R) (y:=y) (by unfold slope;positivity) (by unfold offset;positivity)
    (Braid.tax_nn h.ep (Nat.cast_nonneg _) h.mass _ _ _) (by unfold factor;positivity)
    (by unfold discard vol;positivity) (by unfold gain;positivity) hz hZ he ?_
  refine (mul_le_mul_right hy _).trans (hf.trans ?_)
  refine add_le_add (add_le_add ?_ (by rw [hm])) (mul_le_mul_right (h.loss hp hr) _)
  have hw := Finset.sum_le_sum (s:=Finset.univ) fun π _ => hpairs π
  rwa [weighted ha.le (fun π => f π (.flags ∅)),hm] at hw

end Bulk.Turn.Beacon

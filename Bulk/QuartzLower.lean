module

public import Bulk.QuartzPrice
public import Bulk.QuartzRestore
public import Bulk.WeaveToll

/-! # Solving the marked comparison with the conditional toll -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Quartz
open MeasureTheory Set Classical Block Route Survive Turn Turn.Beacon Pinned
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D B : ℝ}
open Cut Limit
open scoped Nat
variable {Z : ℝ≥0∞} {z y : ℝ}

variable {R : Setting} [NeZero X.N] {f : Data n X.N}

lemma lower (h : Fits X R H j) (ha : 0 < X.α)
    (hz : 0 ≤ z) (hZ : Z ≠ ∞) (he : Enough X R n z y)
    (hf : Estimate X R f) (hm : ∑ π, f π (.flags ∅) = Z)
    (hr : lossSum R f ≤ Z * ENNReal.ofReal (discard R))
    (hy : Z * ENNReal.ofReal y ≤ ∑ π, f π .count)
    (hpairs : ∀ π, f π .pairs ≤ f π (.flags ∅) * ENNReal.ofReal (pairCost X π)) :
    Z * ENNReal.ofReal z ≤ ∑ π, f π (.flags ∅) * ENNReal.ofReal (same π) := by
  have h₀ := h.good.pos
  have h₁ := h.mass
  have h₂ := h.price
  have h₃ := sub_nonneg.mpr h.le
  refine solve (a:=slope X) (d:=offset X n) (c:=cost X R) (t:=factor X R) (l:=discard R)
    (g:=gain X R) (y:=y) (by unfold Beacon.slope;positivity) (by unfold offset;positivity)
    (Braid.tax_nn h.ep (Nat.cast_nonneg _) h.mass _ _ _) (by unfold factor;positivity)
    (by unfold Beacon.discard vol;positivity) (by unfold gain;positivity) hz hZ he ?_
  refine (mul_le_mul_right hy _).trans (hf.trans ?_)
  refine add_le_add (add_le_add ?_ (by rw [hm])) (mul_le_mul_right hr _)
  have hw := Finset.sum_le_sum (s:=Finset.univ) fun π _ => hpairs π
  rwa [weighted ha.le (fun π => f π (.flags ∅)),hm] at hw

end Bulk.Quartz

module

public import Bulk.TurnReturn
public import Bulk.GridLowerMeasurable

/-! # All simultaneous flag events are bounded on the original grid -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}
open Cut Limit


open scoped Nat

def Rare (X : Par) (n j J : ℕ) (T r p : ℝ) (hj : 2*(j+1) ≤ J) :=
  ∀ V : Finset (Vertex X.N), gridMean X.v X.L T X.m (fun w : Legs n J =>
    flagBound X.v X.N X.s X.h r (X.ν/2) X.α (p/4) X.m X.K X.M₁ V
      (fun i => firstArm hj (w i)) (fun i => secondArm hj (w i))
      fun i => secondAnchor hj (w i)) ≤ ENNReal.ofReal (p^V.card)

variable [NeZero X.N] {W : Mix n j}

lemma trace_rare (h : Good X H j) (hv : IsRepulsive X.v) (hp : 0 < p)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K (p/16) G (W G))
    (hT : 0 < T) (hj : 2*(j+1) ≤ J) (hh : X.h = 1/T/((J:ℝ)+1))
    {r : ℝ} (hr : X.r₀ ≤ r) (hf : Rare X n j J T r p hj)
    (V : Finset (Vertex X.N)) :
    ∑ π, trace X W T J π V ≤ (n ! : ℝ≥0∞) * gridPart X.v X.L T X.m J n *
      ENNReal.ofReal (p^V.card) := by
  have hN : 0 < X.N := NeZero.pos _
  have hL : 0 < X.L := by unfold Par.L; have := h.side;positivity
  have hb : X.r₀ ≤ r := hr
  have hm := GridLower.measurable_flagBound_prod (n := n) (j := j)
    hv.measurable X.N X.s X.h r (X.ν/2) X.α (p/4) X.m X.K X.M₁ V
  rw [sum_trace hv.measurable hw]
  refine le_trans ?_ (mul_le_mul_right (hf V) _)
  erw [gridMean_eq_arms hv hL hT X.m n J j hj
    (fun P Q B => flagBound X.v X.N X.s X.h r (X.ν/2) X.α (p/4) X.m X.K X.M₁ V P Q B) hm]
  rw [← hh]
  exact lintegral_mono fun A => lintegral_mono fun B => mul_le_mul_right
    (cutFlags_le hv.measurable hw h hb (by positivity) (by linarith) A B V) _

end Bulk.Turn

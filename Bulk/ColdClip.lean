module

public import Bulk.TwistMask
public import Gas.Suppress

/-! # Separate the geometric loss in the mask from the number of trials -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector

open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal
open BoseGas2D.Gas.Phase

lemma clipped {T x δ : ℝ} {b t : ℕ} {z : Gas.Plane} (hT : 0 < T) (ht : 1/T ≤ (t:ℝ))
    (hz : |z 0| ≤ 1/2) (hd : 0 ≤ δ) (he : 2*δ ≤ Real.exp (-x))
    (hx : 0 ≤ x) (hl : x ≤ (b:ℝ)/T * (z 0)^2 / 16) :
    δ + (1-δ) * (rate z^b)^t ≤ Real.exp (-x) := by
  exact loss_cap hT ht hz hd he hx hl

end Bulk.Vector

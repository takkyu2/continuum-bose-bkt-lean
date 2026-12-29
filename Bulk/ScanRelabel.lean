module

public import Bulk.GridLaw
public import Bulk.Triangular
public import BoseGas2D.Gas.LoopGasSplit
public import Bulk.CountBoundMean

/-! # Two directions for a path test depending on earlier labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}

open BoseGas2D.Gas

lemma same_weight (π : Perm (Fin n)) (w : Legs n j) :
    legsWeight v L T m (w ∘ π) = legsWeight v L T m w := by
  unfold legsWeight
  rw [pairSum_comp]
  simp_rw [← links_permCongr]
  exact congrArg (· * _) (Equiv.sum_comp π.permCongr
    (fun σ => links (fun w w' => ∑' u, liftKernel L (1/T/(j+1)) u w w') σ w))

lemma relabel (π : Perm (Fin n)) (F : Legs n j → ℝ≥0∞) :
    gridMean v L T m (fun w => F (w ∘ π)) = gridMean v L T m F := by
  unfold gridMean
  rw [← lintegral_comp_relabel (ν := planeLegs L j) π (fun w => legsWeight v L T m w * F w)]
  simp only [same_weight]

def total (y : Fin n → (Fin n → Arm r) → Arm r → ℝ) (W : Fin n → Arm r) :=
  ∑ i, y i W (W i)

theorem measurable_total {y : Fin n → (Fin n → Arm r) → Arm r → ℝ}
    (hy : Adapted y) : Measurable (total y) :=
  Finset.measurable_fun_sum _ fun i _ => (hy.meas i).comp (measurable_id.prodMk (measurable_pi_apply i))

theorem two_tails (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    {F : Legs n j → ℝ} (hf : Measurable F) {E : Legs n j → Prop} {x z : ℝ} (hx : 0 ≤ x)
    (he : ∀ w, E w → 2*z ≤ F w + F (w ∘ Fin.revPerm))
    (hm : gridMean v L T m (fun w => ENNReal.ofReal (Real.exp (F w))) ≤ ENNReal.ofReal x) :
    gridMean v L T m (fun w => if E w then 1 else 0) ≤ ENNReal.ofReal (2 * (Real.exp (-z) * x)) := by
  rw [two_mul]
  refine CountBound.gridMean_event_le hv hL hT hf hx hx (Y:=fun w => F (w ∘ Fin.revPerm))
    (fun w hw => ?_) hm ?_
  · by_contra! h
    linarith [he w hw]
  rw [relabel Fin.revPerm (fun w => ENNReal.ofReal (Real.exp (F w)))]
  exact hm

end Bulk.Scan

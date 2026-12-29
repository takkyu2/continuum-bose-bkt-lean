module

public import Bulk.SpreadSwap
public import Bulk.SpreadBill
public import Bulk.SpreadFactor

/-! # Bounding the shifted and clipped rows at the next scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spread

open MeasureTheory Finset Classical Metric
open scoped ENNReal
open FieldBound Local

variable {n m : ℕ} {A L r d M : ℝ} {v : Space → ℝ≥0∞}

variable {C : Rows n} {f : (Fin n → Space) → ℝ} {b : ℝ}

lemma shift_bound (hu : Safe C L A) (ha : 0 ≤ A) (hL : 0 < L) (hf : IsNice L f)
    (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    bill L (update C A r) f ≤
      (1+1/t)* bill L C f + (1+t)*A*(2*r)^2 * (∫ X in cells _ L, gradSq f X) := by
  have : IsFiniteMeasure (volume.restrict (ball (0:Space) (2*r))) := finite_ball _
  have hi (i : Fin n) : IntegrableOn (fun z => ∫ X in cells _ L, C i (X + Pi.single i z) * f X ^ 2)
      (ball (0:Space) (2*r)) := (product hu hL hf r i).integral_prod_right
  refine (sum_le_sum (fun i _ => swap hu ha hL hf hr i)).trans ?_
  rw [← sum_div,← integral_finsetSum _ (fun i _ => hi i),div_le_iff₀ (vol_pos (by positivity))]
  refine (setIntegral_mono_on (integrable_finsetSum _ (fun i _ => hi i))
    (integrable_const _) measurableSet_ball
    (g:=fun _ => (1+1/t)* bill L C f + (1+t)*A*(2*r)^2 * (∫ X in cells _ L, gradSq f X))
      fun z hz => moved hu ha hL hf ht (by rw [mem_ball, dist_zero_right] at hz;exact hz.le)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,mul_comm]
  rfl

def Pays (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (C : Rows n) (b : ℝ) :=
  ∀ f, IsNice L f → bill L C f ≤ factor b * formEnergy L (energy v L m) f

lemma Pays.next (hp : Pays v L m C b) (hv : Measurable v) (hu : Safe C L A)
    (ha : 0 ≤ A) (hL : 0 < L) (hr : 0 < r) (hb : 1 ≤ b) (hc : A*r^2*b^2 ≤ 1) :
    Pays v L m (update C A r) (2*b) := by
  intro f hf
  have hb0 := one_pos.trans_le hb
  refine (shift_bound hu ha hL hf hr (by positivity : 0 < 8*b)).trans ?_
  have h := mul_le_mul_of_nonneg_right (next_factor hb hc) (energy_pos hv hL hf m)
  rw [add_mul,mul_assoc (1+_)] at h
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (hp _ hf) (by positivity))
    (mul_le_mul_of_nonneg_left (grad_le hv hL hf m) (by positivity))) h

end Bulk.Spread

module

public import Bulk.ShiftTarget
public import Bulk.ShiftMinimum
public import Bulk.TwistLoss

/-! # A loss test for one winding vector and its complementary tail -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Finset Classical BoseGas2D
open scoped ComplexConjugate
open BoseGas2D.Gas.Phase

open Bulk.Vector Bulk.Cubic
variable {n : ℕ} [NeZero n]
variable {z : Space} {w : Fin 3 → ℤ} {D J H t : ℝ}

def share := alpha^3/8
lemma share_pos : 0 < share := by unfold share;have := alpha_pos;positivity

def budget (M u : ℕ) (z : Space) (A : Mask n) :=
  if ready M z A ∧ 1/2 ≤ factor (n/6) u then share else 0

structure Plan (w : Fin 3 → ℤ) (D J : ℝ) (m : ℕ) : Prop where
  scale : 4 ≤ m
  band : 0 ≤ D
  nonneg : 0 ≤ J
  bounds : ∃ U H : ℝ, inside H w ∧ Real.sqrt m + D + H ≤ U ∧ 2*U ≤ m ∧
    alpha^3 ≤ localMass m U ^ 3 * J

def ticket (M : ℕ) {m : ℕ} (hz : Function.Injective (code z)) (hw : w ≠ 0)
    (h : Plan w D J m) : Test M where
  z := z
  jump _ _ := 0
  still _ := rfl
  pay := price z w D J
  meas := price_meas
  nonneg := price_nn h.nonneg
  zero := price_zero hz hw h.band
  minimum := minimum_price
  budget := budget M (2*m) z
  pos A := by unfold budget;split;exact share_pos.le;exact le_rfl
  valid := by
    intro n _ A g
    simp only [Bulk.Phase.lineSum,zero_mul,sum_const_zero,add_zero]
    unfold budget
    split
    · rename_i hv
      let f : Data n → ℝ := fun y => price z w D J (y.1 - g y.2)
      refine multi (pow_nonneg alpha_pos.le 3) hv.1 hv.2
        (f:=f) (fun y => price_nn h.nonneg _) ?_
      intro x
      obtain ⟨U,H,hw,hU,hb,hc⟩ := h.bounds
      unfold f
      rw [roll_box]
      exact price_floor h.scale hU hb hw h.nonneg hc z _
    · rw [mul_zero]
      exact sum_nonneg fun _ _ => price_nn h.nonneg _

end Bulk.RelayShift

module

public import Bulk.BasinCost

/-! # The one-time local lower bound at the selected particle number -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Basin
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet Current
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {f : Space → ℝ} {o p : Space} {L T s t h a b c d ε R x y z : ℝ}
    {n j k m i q N : ℕ} {U V K M : ℝ≥0∞} {Z Y : ℕ → ℝ≥0∞}
open Rivulet

variable {r C D A u α : ℝ}

theorem winner_load (w : Shape v L T s ε o q i)
    (c : Cost w.valid w.period w.temperature q i s ε x a b r D C A α u)
    (hW : Measurable W) (hp : Periodic L W) (hu : ∀ p, W p ≤ 1) (hl : ∀ p, 1 ≤ fac a * W p)
    (h : Winner x a N (n+1+1) (total v L (1/T) W)) (hk : n+1+1+i*q ≤ 2*N) :
    ENNReal.ofReal (u*r) * total v L (1/T) W (n+1+1) ≤
      loadAt w.valid w.period (one_div_pos.mpr w.temperature) W (4*Brook.radius s) (n+1) o := by
  have hb := zero_lt_one.trans_le c.lower
  have ha := c.ratio
  have hr := c.radius
  have he := earlier h hW hu hl c.large
  have hx : 0 ≤ x := by linarith [h.pos,h.slope]
  have hm := w.compare_local hW hp hu hl hb.le c.payment he (preceding h)
  have hh := more h hW hu hl hk c.small o
  have hf := total_finite w.valid w.period w.temperature hu ENNReal.one_ne_top (n+1+1)
  have hd : expense (i*q) s T v ≠ 0 := by rw [c.invoice];positivity
  refine absorb hf hd (expense_fin _ _ _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fac_fin _))
      (charge_fin _ _ _ _) (charge_budget w c) (hm.trans ?_)
  rw [mul_assoc (ENNReal.ofReal ε),mul_assoc (ENNReal.ofReal (D*r)) (fac _)]
  refine add_le_add (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right ?_ _)) _)
    (mul_le_mul_right hh _)
  exact error_scale hx c.scale c.radius c.upper c.error c.returnCost le_rfl _

end Bulk.Basin

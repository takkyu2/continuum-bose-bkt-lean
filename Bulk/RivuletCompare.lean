module

public import Bulk.RivuletLimits

/-! # Comparison by a confined inserted cycle after removal of the time mesh -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rivulet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}

variable {q : ℕ}

theorem Shape.compare (w : Shape v L T s ε o q i) (hW : Measurable W) (hp : Periodic L W)
    (hu : ∀ x, W x ≤ 1) (hw : ∀ x, 1 ≤ ENNReal.ofReal (Real.exp a)*W x)
    (hb : 0 ≤ b) (hb' : 2⁻¹ * ((i*q:ℕ) * (1/T * Brook.bill s T v (i*q))) ≤ b)
    (n : ℕ) :
    ENNReal.ofReal b * total v L (1/T) W (n+1) ≤
      expense (i*q) s T v *
        (Current.loadAt w.valid w.period (one_div_pos.mpr w.temperature) W (4*Brook.radius s) n o +
          ENNReal.ofReal ε * extra L (1/T) (Brook.radius s) W o n (lifted v L (1/T))) +
        charge i (i*q) a b * Current.loadAt w.valid w.period (one_div_pos.mpr w.temperature)
          W (Brook.radius s) (n+i*q) o := by
  have ht := one_div_pos.mpr w.temperature
  have hf := base_limit w.valid w.period ht hW hu (n+1)
  have hd := disk_limit w.valid w.period ht hW hu (4*Brook.radius s) o n
  have hr : 0 < Brook.radius s := by have := w.pos;unfold Brook.radius;positivity
  have he := extra_limit w.valid w.period ht hW hu hr o n
  have hk := disk_limit w.valid w.period ht hW hu (Brook.radius s) o (n+i*q)
  refine le_of_tendsto_of_tendsto
    (ENNReal.Tendsto.const_mul hf (Or.inr ENNReal.ofReal_ne_top))
    ((ENNReal.Tendsto.const_mul (hd.add (ENNReal.Tendsto.const_mul he (Or.inr ENNReal.ofReal_ne_top)))
      (Or.inr (expense_fin _ _ _ _))).add
        (ENNReal.Tendsto.const_mul hk (Or.inr (charge_fin _ _ _ _)))) ?_
  filter_upwards with m
  have hx := w.grid hW hp hw hb hb' m n
  rw [show n+1+i*q = n+i*q+1 by omega] at hx
  exact hx

theorem Shape.compare_local (w : Shape v L T s ε o q i) (hW : Measurable W)
    (hp : Periodic L W) (hu : ∀ x, W x ≤ 1)
    (hw : ∀ x, 1 ≤ ENNReal.ofReal (Real.exp a)*W x)
    (hb : 0 ≤ b) (hb' : 2⁻¹ * ((i*q:ℕ) * (1/T * Brook.bill s T v (i*q))) ≤ b)
    (ho : AtMost v L (1/T) (4*Brook.radius s) W n K) (hV : total v L (1/T) W (n+1) ≤ V) :
    ENNReal.ofReal b * total v L (1/T) W (n+1+1) ≤
      expense (i*q) s T v *
        (Current.loadAt w.valid w.period (one_div_pos.mpr w.temperature) W (4*Brook.radius s) (n+1) o +
          ENNReal.ofReal ε * (ENNReal.ofReal (64*(4*Brook.radius s)^3) *
            (pheat L (2*(1/T)) 0 * V) + 2*K)) +
        charge i (i*q) a b * Current.loadAt w.valid w.period (one_div_pos.mpr w.temperature)
          W (Brook.radius s) (n+1+i*q) o := by
  have hr : 0 < Brook.radius s := by have := w.pos;unfold Brook.radius;positivity
  exact (w.compare hW hp hu hw hb hb' (n+1)).trans (add_le_add
    (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right
      (extra_bound w.valid w.period (one_div_pos.mpr w.temperature) hW hu hr o ho hV) _)) _) le_rfl)

end Bulk.Rivulet

module

public import Bulk.RotorGrid
public import Bulk.ShiftPlan

/-! # An observable paying for one total winding, including zero -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal
open Bulk.Cut Bulk.Vector Bulk.Limit Bulk.Block
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}

lemma priced {z : Space} {w : Fin 3 → ℤ} {D J : ℝ} {l : ℕ} (h : Plan w D J l) :
    Cost z (2*l) (fun x => price z w D J x / share) := by
  have hs := share_pos
  have hh := h.nonneg
  refine ⟨price_meas.div_const _,fun _ => div_nonneg (price_nn hh _) hs.le,
    ⟨_,div_nonneg (by positivity : 0 ≤ 1+J) hs.le,
      fun _ => div_le_div_of_nonneg_right (price_le hh _) hs.le⟩,?_⟩
  intro t
  rw [fan_div,le_div_iff₀ hs,one_mul,fan_box]
  obtain ⟨U,H,hw,hU,hb,hc⟩ := h.bounds
  exact le_trans (div_le_self (pow_nonneg alpha_pos.le 3) (by norm_num : (1:ℝ) ≤ 8))
    (price_floor h.scale hU hb hw hh hc z _)

lemma earn {p : ℝ → ℝ} {z : Space}
    (h : ENNReal.ofReal (1/2:ℝ) * diagonal v L T m j n (fun _ => 1) ≤
      diagonal v L T m j n (fun u => p (projected z u) / share)) :
    ENNReal.ofReal (share/2) * diagonal v L T m j n (fun _ => 1) ≤
      diagonal v L T m j n (fun u => p (projected z u)) := by
  have hs := share_pos
  have hu : ENNReal.ofReal share ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  rw [show share/2=share*(1/2) by ring,ENNReal.ofReal_mul hs.le,mul_assoc]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [diagonal,diagonal,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun g => ?_
  rw [mul_left_comm,ENNReal.ofReal_div_of_pos hs,ENNReal.mul_div_cancel hu ENNReal.ofReal_ne_top]

end Bulk.Roll

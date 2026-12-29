module

public import Bulk.BrookArcCost

/-! # Integrating the two-point bound against the potential -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}
open BoseGas2D.Gas (links pairSum)
open BoseGas2D.Gas.LoopBounds
open Kernel Limit
variable (f : Fit p s h)
include f

omit f in
lemma two_pay (hv : IsRepulsive v) (hL : 0 < L) (hc : ball o (radius s) ⊆ cell L)
    (hs : 0 < s) {F J : Space → Space → ℝ≥0∞} (hU : ∀ x y,
      F x y * J y x ≤ ENNReal.ofReal G ^ 3 * B * ENNReal.ofReal (heat s 0) * U) :
    (∫⁻ x, ∫⁻ y, F x y * (pairValue v L (y-x) * J y x) ∂room s o ∂room s o) ≤
      B * (ENNReal.ofReal G ^ 4 * (U * ENNReal.ofReal (strength v))) := by
  let A := ENNReal.ofReal G ^ 3 * B * ENNReal.ofReal (heat s 0) * U
  have hh (x : Space) :
      (∫⁻ y, F x y * (pairValue v L (y-x) * J y x) ∂room s o) ≤ A * ENNReal.ofReal (strength v) := by
    refine le_trans ?_ (mul_le_mul_right (pair_room hv hL hc x) A)
    have hm : Measurable fun y => pairValue v L (y-x) :=
      (measurable_pairValue hv.measurable L).comp (by fun_prop)
    rw [← lintegral_const_mul A hm]
    exact lintegral_mono fun y => le_trans (le_of_eq (by rw [mul_comm (pairValue _ _ _),← mul_assoc]))
      (mul_le_mul_left (hU x y) _)
  refine (lintegral_mono hh).trans ?_
  rw [lintegral_const]
  unfold A
  have hr := mul_le_mul_right (room_cap o hs)
    (B*ENNReal.ofReal G^3*U*ENNReal.ofReal (strength v))
  exact le_trans (le_of_eq (by ring)) (hr.trans_eq (by ring))

lemma Fit.pair (hv : IsRepulsive v) (hL : 0 < L) (hc : ball o (radius s) ⊆ cell L)
    (hT : 0 < T) (he : j+1 = 2*r) (ht : 2*(r:ℝ)*h = 1/T)
    (hn : 4*p ≤ k*r) (a b : Fin k) (hab : a < b) (i : Fin (j+1)) :
    (∫⁻ w, loop h j k w * pairValue v L (w b i - w a i) ∂law o s j k) ≤
      zed (path o s h) (k*r) * ENNReal.ofReal (tariff s T v a b) := by
  have hd := separated (path o s h) a b hab i (fun x y => pairValue v L (y-x))
    ((measurable_pairValue hv.measurable L).comp (by fun_prop))
  refine hd.trans_le ?_
  have hr : 0 < r := by omega
  have hs := peak_pos f.pos
  have h₁ := Arc.vac_nn (a-b).val
  have h₂ := Arc.vac_nn (b-a).val
  rw [he,tariff,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow G_pos.le,
    ENNReal.ofReal_mul (by positivity)]
  exact two_pay hv hL hc f.pos (f.arc_bound o hT hr ht hn a b hab)

end Bulk.Brook

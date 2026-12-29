module

public import Bulk.BrookLoop
public import Bulk.BrookTariff

/-! # Cost of a pair of labels on the confined cycle at a fixed phase -/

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

lemma Fit.arc_bound (o : Space) (hT : 0 < T) (hr : 0 < r) (ht : 2*(r:ℝ)*h = 1/T)
    (hn : 4*p ≤ k*r) (a b : Fin k) (hab : a < b) (x y : Space) :
    (run (path o s h) ((b.val-a.val)*(2*r))).1 x y *
      (run (path o s h) ((k-(b.val-a.val))*(2*r))).1 y x ≤
    ENNReal.ofReal G ^ 3 * zed (path o s h) (k*r) * ENNReal.ofReal (heat s 0) *
      ENNReal.ofReal ((√T)^3 * (vacuum (b-a).val + vacuum (a-b).val) + heat s 0) := by
  obtain ⟨h₁,h₂⟩ := Arc.sub_vals hab
  have hi : 0 < b.val-a.val := by omega
  have hj : 0 < k-(b.val-a.val) := by omega
  have hh : (b.val-a.val)*r + (k-(b.val-a.val))*r = k*r := by
    rw [← add_mul,Nat.add_sub_of_le (by omega)]
  have he := f.marks o (Nat.mul_pos hi hr) (Nat.mul_pos hj hr)
    (show 4*p ≤ (b.val-a.val)*r+(k-(b.val-a.val))*r by rwa [hh]) x y
  rw [hh,cut_time hT ht hi,cut_time hT ht hj] at he
  have hv := Arc.vac_nn (b.val-a.val)
  have hv' := Arc.vac_nn (k-(b.val-a.val))
  have hs := peak_pos f.pos
  rw [h₁,h₂,mul_add ((√T)^3),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    mul_left_comm (b.val-a.val) 2 r,mul_left_comm (k-(b.val-a.val)) 2 r]
  exact he

omit f in
lemma room_cap (o : Space) (hs : 0 < s) :
    ENNReal.ofReal (heat s 0) * room s o Set.univ ≤ ENNReal.ofReal G := by
  have hp := peak_pos hs
  rw [room,Measure.restrict_apply_univ,radius,ball_mass _ (by positivity),
    ← ENNReal.ofReal_mul hp.le]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (show ceiling ≤ G from
    le_max_of_le_right (le_max_left _ _)))
  conv_lhs => lhs; rw [← one_mul s,peak_val hs one_pos]
  have := Real.sqrt_pos.mpr hs
  unfold ceiling
  exact le_of_eq (by field_simp)

omit f in
lemma pair_room (hv : IsRepulsive v) (hL : 0 < L) (hc : ball o (radius s) ⊆ cell L)
    (x : Space) : (∫⁻ y, pairValue v L (y-x) ∂room s o) ≤ ENNReal.ofReal (strength v) := by
  rw [← pair_integral hv hL x]
  exact lintegral_mono' (Measure.restrict_mono hc le_rfl) le_rfl

end Bulk.Brook

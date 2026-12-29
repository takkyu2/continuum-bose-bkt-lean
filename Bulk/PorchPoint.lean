module

public import Bulk.CabinLoose

/-! # Heat exposure to a separated set of terminals -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Porch
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}


def limit (b t : ℝ) := Packing.K * (envelope t + 64/b^3)

lemma limit_nn (b t : ℝ) (hb : 0 < b) : 0 ≤ limit b t := by
  unfold limit envelope
  have := Packing.K_pos;positivity

lemma point (ht : 0 ≤ t) (hb : 0 < b) (hl : b ≤ L)
    (hs : ∀ i ∈ S, ∀ w ∈ S, i ≠ w → b ≤ torusNorm L (X i-X w)) (z : Space) (r : ℝ) :
    ∑ i ∈ S, focus L r t (X i) z ≤ limit b t := by
  let a := min (b/4) (√(t+1))
  have ha : 0 < a := by unfold a;positivity
  have h₁ : 2*a < b := by linarith [show a ≤ b/4 from min_le_left ..]
  have he := sum_heat (h₁.trans_le hl) (show 0 < t+1 by positivity) ha (min_le_right ..) X S
    (fun i hi w hw h => h₁.trans_le (hs i hi w hw h)) z
  apply (ENNReal.ofReal_le_ofReal_iff (limit_nn b t hb)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => focus_nn _ _ _ _ _)]
  refine le_trans (sum_le_sum fun i _ => ?_) (he.trans (ENNReal.ofReal_le_ofReal ?_))
  · unfold focus;split
    · exact ENNReal.ofReal_toReal_le
    simp
  have hk := Packing.K_pos
  unfold a limit envelope
  rw [div_eq_mul_one_div,add_comm 1 t]
  refine mul_le_mul_of_nonneg_left ?_ hk.le
  rcases le_total (b/4) (√(t+1)) with h|h
  · rw [min_eq_left h,show 1/(b/4)^3 = 64/b^3 by ring]
    exact le_add_of_nonneg_left (by positivity)
  rw [min_eq_right h]
  exact le_add_of_nonneg_right (by positivity)

end Bulk.Porch

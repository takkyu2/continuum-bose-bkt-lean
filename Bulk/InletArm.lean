module

public import Bulk.InletLoss

/-! # One free bridge observed at any time of the mesh -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inlet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Estuary
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}
open ContactBound

def see (L R : ℝ) (o : Space) (l : Fin (j+1)) (w : Leg j) := disk L (2*R) o (w l)

lemma see_meas (L R : ℝ) (o : Space) (l : Fin (j+1)) :
    Measurable (see L R o l) := inner_meas _ _ measurable_const (measurable_pi_apply _)

lemma arm_loss (hh : 0 < h) (hε : 0 < ε) (hw : Wide R (duration h j) ε)
    (hR : 0 < R) (he : ¬Inside L (4*R) o x) (l : Fin (j+1)) (y : Space) :
    armIntegral h x y (see L R o l) ≤ ENNReal.ofReal ε * mix L R o x *
      walk (2*duration h j) x y := by
  cases l using Fin.cases with
  | zero =>
    have h0 : ¬Inside L (2*R) o x := by unfold Inside at *;linarith
    rw [ContactBound.arm_eq h x y (see_meas _ _ _ _)]
    simp [see,disk,h0]
  | succ l =>
    have ha := start_pos hh l
    have hb := finish_pos hh l
    have ht : 0 < duration h j := by unfold duration;positivity
    unfold see
    rw [DefectBound.armIntegral_apply hh x y (show Measurable (disk L (2*R) o) from
      inner_meas _ _ measurable_const measurable_id)]
    refine (lintegral_mono (fun z => walk_loss ht hε hw ha hb (time_add h l) hR he z y)).trans_eq ?_
    rw [lintegral_const_mul _ (by fun_prop),walk_join (by positivity) (by positivity),
        ← mul_add,time_add]

lemma keep_le (hh : 0 < h) (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ)
    (Y : Paths n j) (w : Leg j) : Bay.keep v L h m Y w ≤ 1 := by
  rw [Bay.keep,ENNReal.ofReal_le_one,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.le)
    (sum_nonneg fun l _ => field_nonneg _ _ _ _ _)

end Bulk.Inlet

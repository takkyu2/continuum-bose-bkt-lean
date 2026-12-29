module

public import Bulk.InletCount

/-! # A one-time estimate uniform in the mesh index -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inlet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Estuary
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}

def extra (L t R : ℝ) (W : Space → ℝ≥0∞) (o : Space) (n : ℕ) (A : Map n) :=
  (↑(n+1:ℕ) : ℝ≥0∞) * trace L (n+1) (special W (mix L R o)) (widen t A)

lemma one_time (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hε : 0 < ε)
    (hw : Wide R (duration h j) ε) (hR : 0 < R) (hW : Measurable W) (hp : Periodic L W)
    (m n : ℕ) (o : Space) (l : Fin (j+1)) :
    avg v L h W m j (n+1) (Estuary.count (see L R o l)) ≤
      avg v L h W m j (n+1) (Estuary.count (pin L (4*R) o)) +
        ENNReal.ofReal ε * extra L (duration h j) R W o n (steps v L h m j) := by
  rw [focus_avg hv hW L h m n (see_meas _ _ _ _),
    focus_avg hv hW L h m n (pin_meas _ _ _ _)]
  refine (mul_le_mul_right (sum_le_sum fun π _ =>
    peak_bound hv hL hh hε hw hR hW hp m o l π) _).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,mul_add,extra,trace,← mul_assoc (↑(n+1:ℕ) : ℝ≥0∞),
    mul_comm (↑(n+1:ℕ) : ℝ≥0∞),Reef.factorial,mul_left_comm (ENNReal.ofReal ε)]

lemma time_sum (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hε : 0 < ε)
    (hw : Wide (Brook.radius s) (duration h j) ε) (hs : 0 < s) (hW : Measurable W)
    (hp : Periodic L W) (m n : ℕ) (o : Space) :
    avg v L h W m j (n+1) (fun Y => ENNReal.ofReal h * Brook.tally L s o Y) ≤
      ENNReal.ofReal (duration h j) *
        (avg v L h W m j (n+1) (Estuary.count (pin L (4*Brook.radius s) o)) +
          ENNReal.ofReal ε * extra L (duration h j) (Brook.radius s) W o n (steps v L h m j)) := by
  have hm := tilted_meas L h hW j
  have he := measurable_legEnergy hv.measurable L h m j
  unfold avg
  rw [sum_scale hm he (tally_meas _ _ _ _ _)]
  have hq := sum_focus (ν:=cellLegs L j) hm he (see_meas (j:=j) L (Brook.radius s) o) (n+1)
  unfold see Estuary.count at hq
  unfold Brook.tally
  rw [hq]
  refine (mul_le_mul_right (sum_le_sum (s:=univ) fun l _ =>
    one_time hv hL hh hε hw (by unfold Brook.radius;positivity) hW hp m n o l) _).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,duration,ENNReal.ofReal_mul (by positivity),
    ← mul_assoc,mul_comm (ENNReal.ofReal h),← Nat.cast_succ,ENNReal.ofReal_natCast]
  <;> rfl

end Bulk.Inlet

module

public import Bulk.InletMark

/-! # Grid traces for tests at the common starting time -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inlet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Estuary
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}
open Cut

lemma first (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h)
    (hW : Measurable W) (hp : Periodic L W) (m j : ℕ)
    {D : Vec Space n → ℝ≥0∞} (hd : Measurable D)
    (hs : Stable L (fun Y : Paths n j => D (atTime Y 0))) :
    avg v L h W m j n (fun Y => D (atTime Y 0)) =
      trace L n (fun P => factors W P * D P) (steps v L h m j) := by
  have hm : Measurable fun P => factors W P * D P := (factors_meas hW).mul hd
  have hk := step_meas (n:=n) hv.measurable L h m j
  refine congrArg (fun b : ℝ≥0∞ => (n ! : ℝ≥0∞)⁻¹ * b) (sum_congr rfl fun π _ => ?_)
  change peak v L h W m π (fun Y : Paths n j => D (atTime Y 0)) = _
  rw [project (F:=fun Y : Paths n j => D (atTime Y 0)) hv.measurable hL hh hW hp (hd.comp (time_meas _ _)) hs,
    ← wrap_tag,← take_panel (tag_meas hm hk)]
  have he (P Q : Vec Space n) : pathInt (energy v L m) h j P Q
      (fun Y => D (atTime Y 0)) = steps v L h m j P Q * D P :=
    pathInt_start (measurable_energy hv.measurable _ _) (energy_nonneg _ _ _) hh _ _ _ _
  unfold tag
  simp only [Function.comp_apply,he,mul_assoc,mul_comm,mul_left_comm]

lemma first_base (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h)
    (hW : Measurable W) (hp : Periodic L W) (m j n : ℕ) :
    avg v L h W m j n (fun _ => 1) = trace L n (factors W) (steps v L h m j) := by
  simpa only [mul_one] using first hv hL hh hW hp m j (D:=fun _ : Vec Space n => 1)
    measurable_const (fun _ _ => rfl)

lemma disk_per (L R : ℝ) (o : Space) : Periodic L (disk L R o) := by
  intro u y
  simp only [disk,Inside,add_sub_right_comm,Choice.torusNorm_add_period]

lemma first_pin (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h)
    (hW : Measurable W) (hp : Periodic L W) (m j n : ℕ) (R : ℝ) (o : Space) :
    avg v L h W m j n (Estuary.count (pin L R o)) =
      trace L n (mark W (disk L R o)) (steps v L h m j) := by
  refine first hv hL hh hW hp m j (D:=Current.probe (n:=n) (disk L R o))
    (Finset.measurable_sum _ fun i _ => inner_meas _ _ measurable_const (measurable_pi_apply i)) ?_
  exact fun Y u => sum_congr rfl fun i _ => disk_per L R o _ _

end Bulk.Inlet

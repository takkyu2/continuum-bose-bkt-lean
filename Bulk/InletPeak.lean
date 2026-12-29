module

public import Bulk.InletSpot

/-! # Comparison of single-label traces before summing over permutations -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inlet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Estuary
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}
open Cut

lemma distribute {A B : Map n} (ha : Measurable (Function.uncurry A))
    (L : ℝ) (π : Perm (Fin n)) (r : ℝ) :
    panel L π (fun P Q => A P Q + ENNReal.ofReal r * B P Q) =
      panel L π A + ENNReal.ofReal r * panel L π B := by
  unfold panel
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
  refine tsum_congr fun u => ?_
  have hm : Measurable fun P : Vec Space n => A P (fun i => P (π i) + period L (u i)) :=
    ha.comp (show Measurable fun P : Vec Space n => (P,fun i => P (π i) + period L (u i)) by fun_prop)
  rw [lintegral_add_left hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma peak_bound (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hε : 0 < ε)
    (hw : Wide R (duration h j) ε) (hR : 0 < R) (hW : Measurable W) (hp : Periodic L W)
    (m : ℕ) (o : Space) (l : Fin (j+1)) (π : Perm (Fin (n+1))) :
    peak v L h W m π (fun Y => see L R o l (Y 0)) ≤
      peak v L h W m π (fun Y : Paths (n+1) j => pin L (4*R) o (Y 0)) +
      ENNReal.ofReal ε * Pairs L π (tag (special W (mix L R o))
        (wrap L (widen (duration h j) (steps v L h m j)))) := by
  have hf : Measurable fun Y : Paths (n+1) j => see L R o l (Y 0) :=
    (see_meas _ _ _ _).comp (measurable_pi_apply _)
  have hg : Measurable fun Y : Paths (n+1) j => pin L (4*R) o (Y 0) :=
    (pin_meas _ _ _ _).comp (measurable_pi_apply _)
  have hs : Stable L (fun Y : Paths (n+1) j => pin L (4*R) o (Y 0)) :=
    fun _ _ => disk_per L (4*R) o _ _
  have hm := tag_meas (special_meas hW (mix_meas L R o) n)
    (widen_meas (step_meas hv.measurable L h m j) (duration h j))
  have he (P Q : Vec Space (n+1)) :
      pathInt (energy v L m) h j P Q (fun Y => pin L (4*R) o (Y 0)) =
        steps v L h m j P Q * disk L (4*R) o (P 0) :=
    pathInt_start (measurable_energy hv.measurable _ _) (energy_nonneg _ _ _) hh j P Q
      (fun X => disk L (4*R) o (X 0))
  rw [project hv.measurable hL hh hW hp hf (mark_stable _ _ _ _),
    project hv.measurable hL hh hW hp hg hs,← wrap_tag,← take_panel hm]
  simp_rw [he]
  have ha : Measurable (Function.uncurry fun P Q : Vec Space (n+1) =>
      factors W P * (steps v L h m j P Q * disk L (4*R) o (P 0))) :=
    ((factors_meas hW).comp measurable_fst).mul ((step_meas hv.measurable L h m j).mul
      (inner_meas _ _ measurable_const ((measurable_pi_apply _).comp measurable_fst)))
  rw [← distribute ha]
  refine panel_mono (fun P Q => le_trans (mul_le_mul_right
    (mark_bound hv hh hε hw hR L m o l P Q) _) (le_of_eq ?_)) L π
  unfold tag special
  ring

end Bulk.Inlet

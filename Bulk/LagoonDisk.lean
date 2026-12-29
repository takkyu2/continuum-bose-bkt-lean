module

public import Bulk.LagoonPeel

/-! # Testing a ball and its complement on the torus -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lagoon
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}

instance (L s : ℝ) (o p : Space) : Decidable (Inside L s o p) := by
  unfold Inside;infer_instance

def disk (L s : ℝ) (o p : Space) : ℝ≥0∞ := if Inside L s o p then 1 else 0
def outside (L s : ℝ) (o p : Space) : ℝ≥0∞ := if Inside L (2*s) o p then 0 else 1

@[fun_prop] lemma inner_meas (L s : ℝ) {Ω : Type} [MeasurableSpace Ω] {p q : Ω → Space}
    (hp : Measurable p) (hq : Measurable q) :
    Measurable fun z => disk L s (p z) (q z) :=
  Measurable.ite (measurableSet_lt ((Choice.measurable_torusNorm _).comp (hq.sub hp))
    measurable_const) measurable_const measurable_const

@[fun_prop] lemma outer_meas (L s : ℝ) (o : Space) : Measurable (outside L s o) :=
  Measurable.ite (measurableSet_lt ((Choice.measurable_torusNorm _).comp
    (measurable_id.sub measurable_const)) measurable_const) measurable_const measurable_const

lemma volume_inner (hL : 0 < L) (hs : 0 < s) (o : Space) :
    (∫⁻ p in cell L, disk L s o p) ≤ ENNReal.ofReal (64*s^3) := by
  let A := {x | Inside L s o x}
  have ha : MeasurableSet A :=
    measurableSet_lt ((Choice.measurable_torusNorm _).comp
      (measurable_id.sub measurable_const)) measurable_const
  have he : disk L s o = A.indicator (fun _ => 1) := by
    funext p;by_cases h : Inside L s o p <;> simp [disk,A,h]
  rw [he,lintegral_indicator ha,setLIntegral_const,one_mul,Measure.restrict_apply ha]
  refine le_trans (measure_mono ?_) (Choice.volume_near_le hL hs 0 o)
  intro x hx
  exact ⟨by simpa using hx.2, (show torusNorm L (x-o) < s from hx.1).le⟩

lemma inner_shift (hL : 0 < L) (s t : ℝ) (o q : Space) :
    (∫⁻ p in cell L, disk L s o p * hop L t p q) =
      ∫⁻ z, ENNReal.ofReal (Bulk.heat t z) * disk L s (o-z) q := by
  have hp : Periodic L (disk L s o) := by
    intro u y;simp only [disk,Inside,add_sub_right_comm,Choice.torusNorm_add_period]
  have hm : Measurable (disk L s o) := inner_meas _ _ measurable_const measurable_id
  simp_rw [hop,mul_comm (disk _ _ _ _),pheat_sub_comm L t q]
  rw [lintegral_cell_pheat_mul hL t q hm hp,← lintegral_add_right_eq_self _ q]
  refine lintegral_congr fun z => ?_
  simp only [add_sub_cancel_right,disk,Inside,show z+q-o = q-(o-z) by abel]

end Bulk.Lagoon

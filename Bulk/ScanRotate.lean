module

public import Bulk.ScanMeas
public import Bulk.SlabPaths

/-! # Time rotation leaves simultaneous failures unchanged -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

def event (f : Fee L r) (U : Finset (Box k)) (A θ : ℝ) (W : Fin n → Arm r) : Prop :=
  ∀ x ∈ U, θ ≤ (failed f A W x).card

lemma measurable_event (f : Fee L r) (U : Finset (Box k)) (A θ : ℝ) :
    Measurable fun W : Fin n → Arm r => if event f U A θ W then (1:ℝ≥0∞) else 0 := by
  have he : {W : Fin n → Arm r | event f U A θ W} =
      ⋂ x ∈ U, {W | θ ≤ (failed f A W x).card} := by
    ext
    simp [event]
  refine Measurable.ite ?_ measurable_const measurable_const
  rw [he]
  exact Finset.measurableSet_biInter _ fun x _ =>
    measurableSet_le measurable_const (meas_failed f A x)

lemma rotate (f : Fee L r) (A θ : ℝ) (U : Finset (Box k)) (hv : Measurable v)
    (hL : 0 < L) (hT : 0 < T) (m n : ℕ) (a : ℕ) (ha : a+r ≤ j) :
    gridMean v L T m (fun W : Legs n j =>
      if event f U A θ (segment a r W) then 1 else 0) =
    gridMean v L T m (fun W : Legs n j =>
      if event f U A θ (segment 0 r W) then 1 else 0) := by
  let F := fun W : Fin n → Arm r => if event f U A θ W then (1:ℝ≥0∞) else 0
  have hm : Measurable F := measurable_event f U A θ
  have hp : ∀ W (u : Fin n → Fin 3 → ℤ), F (fun i l => W i l + period L (u i)) = F W := by
    intro W u
    have he : event f U A θ (fun i l => W i l + period L (u i)) ↔ event f U A θ W := by
      simp only [event,periodic f hL]
    unfold F
    by_cases e : event f U A θ W
    · exact Eq.trans (ite_eq_left (he.mpr e)) (ite_eq_left e).symm
    exact Eq.trans (ite_eq_right (he.not.mpr e)) (ite_eq_right e).symm
  unfold gridMean
  have hz : 0 + r ≤ j := by omega
  simp_rw [segment_eq ha,segment_eq hz]
  simpa only [F,zero_add] using congrArg (fun w => ((n.factorial : ℝ≥0∞) *
    gridPart v L T m j n)⁻¹ * w) (Slab.lintegral_legsWeight_rotate hv hL hT m hm hp a ha)

lemma meas_segment (a : ℕ) :
    Measurable fun W : Legs n j => segment a r W :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun l =>
    (measurable_pi_apply _).comp (measurable_pi_apply i)

end Bulk.Scan

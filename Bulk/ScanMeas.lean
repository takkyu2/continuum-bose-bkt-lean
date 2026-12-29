module

public import Bulk.ScanFee

/-! # Measurability of the tests before and after orienting the labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

variable {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Fin n → Arm r}

lemma mem_meas (x : Box k) (I : Finset (Fin n)) (l : Fin n) (hw : Measurable W) :
    MeasurableSet {ω | l ∈ observers L x (W ω) I} := by
  by_cases hl : l ∈ I
  · simp only [observers,mem_filter,hl,true_and]
    exact (measurableSet_visits _ _ _ _).preimage ((measurable_pi_apply l).comp hw)
  simp [observers,hl]

lemma flag_meas (f : Fee L r) (x : Box k) (I : Finset (Fin n)) (hw : Measurable W)
    {a z : Ω → Space} (ha : Measurable a) (hz : Measurable z) (A : ℝ) (p : ℝ≥0∞) :
    MeasurableSet {ω | flagged f I (W ω) x (a ω) (z ω) A p} := by
  have h₁ : Measurable fun ω => ((observers L x (W ω) I).card : ℝ) := by
    have he (ω : Ω) : ((observers L x (W ω) I).card : ℝ) =
        ∑ l : Fin n, if l ∈ observers L x (W ω) I then (1:ℝ) else 0 := by simp
    simp_rw [he]
    exact Finset.measurable_fun_sum _ fun l _ =>
      Measurable.ite (mem_meas _ _ _ hw) measurable_const measurable_const
  have h₂ : Measurable fun ω => ∑ l ∈ observers L x (W ω) I, f.cost (W ω l) (a ω) (z ω) := by
    have he (ω : Ω) : ∑ l ∈ observers L x (W ω) I, f.cost (W ω l) (a ω) (z ω) =
        ∑ l, if l ∈ observers L x (W ω) I then f.cost (W ω l) (a ω) (z ω) else 0 := by simp
    simp_rw [he]
    refine Finset.measurable_fun_sum _ fun l _ =>
      Measurable.ite (mem_meas _ _ _ hw) ?_ measurable_const
    exact f.meas.comp (((measurable_pi_apply l).comp hw).prodMk (ha.prodMk hz))
  exact (ha (FieldBound.measurableSet_boxOf L k ↑(boxNear 1 {x}))).inter
    ((measurableSet_le (hz.sub ha).norm measurable_const).inter
      ((measurableSet_le h₁ measurable_const).inter (measurableSet_le measurable_const h₂)))

lemma meas_alert (f : Fee L r) (U : Finset (Box k)) (A : ℝ) (i : Fin n) (hw : Measurable W)
    {a z : Ω → Space} (ha : Measurable a) (hz : Measurable z) :
    Measurable fun ω => alert f U A i (W ω) (a ω) (z ω) := by
  unfold alert
  refine Measurable.ite ?_ measurable_const measurable_const
  simp only [setOf_exists]
  exact MeasurableSet.iUnion fun x => by
    by_cases hx : x ∈ U
    · simpa [hx] using flag_meas f x (Finset.Iio i) hw ha hz A 1
    simp [hx]

theorem adapted_alert (f : Fee L r) (U : Finset (Box k)) (A : ℝ) :
    Adapted (n:=n) (takeEnds (alert f U A)) := by
  refine ⟨fun i => meas_alert f U A i measurable_fst
    ((measurable_pi_apply 0).comp measurable_snd) ((measurable_pi_apply _).comp measurable_snd),?_⟩
  intro i W W' he
  funext w
  simp only [takeEnds,alert,same_flag he]

lemma meas_failed (f : Fee L r) (A : ℝ) (x : Box k) :
    Measurable fun W : Fin n → Arm r => ((failed f A W x).card : ℝ) := by
  simp only [failed, Finset.card_filter]
  push_cast
  exact Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (flag_meas (W:=fun w : Fin n → Arm r => w)
      (a:=fun w => w i 0) (z:=fun w => w i (Fin.last r)) f x (univ.erase i) measurable_id
      (by fun_prop) (by fun_prop) A 2) measurable_const measurable_const

end Bulk.Scan

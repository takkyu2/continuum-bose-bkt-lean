module

public import Bulk.ScanRate
public import Bulk.ChoiceTorus
public import Bulk.UnfoldLegs

/-! # Quantitative separation tests on a torus -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

variable {ζ : ℝ}

def near (L ζ : ℝ) (d : Space) : ℝ≥0∞ := if torusNorm L d ≤ ζ then 1 else 0

@[fun_prop] lemma near_meas (L ζ : ℝ) : Measurable (near L ζ) :=
  Measurable.ite (measurableSet_le (Unfold.measurable_torusNorm L) measurable_const)
    measurable_const measurable_const

lemma near_per (L ζ : ℝ) (a z : Space) (u u' : Fin 3 → ℤ) :
    near L ζ ((a + period L u) - (z + period L u')) = near L ζ (a-z) := by
  rw [add_sub_add_comm,← Unfold.period_sub]
  simp only [near,Unfold.torusNorm_add_period]

lemma near_price (hL : 0 < L) (hz : 0 < ζ) (a z : Space) :
    ∫⁻ x in cell L, near L ζ (a+x-z) ≤ ENNReal.ofReal (64*ζ^3) := by
  let S := {x | x ∈ cell L ∧ torusNorm L (x-(z-a)) ≤ ζ}
  have hs : MeasurableSet S := (Unfold.measurableSet_cell _).inter
    (measurableSet_le ((Unfold.measurable_torusNorm L).comp (measurable_id.sub_const (z-a)))
      measurable_const)
  have he : (cell L).indicator (fun x => near L ζ (a+x-z)) =
      S.indicator (fun _ => (1:ℝ≥0∞)) := by
    funext x
    simp only [near,indicator,S,mem_setOf_eq,show a+x-z=x-(z-a) by abel]
    split_ifs <;> tauto
  rw [← lintegral_indicator (Unfold.measurableSet_cell _),he,lintegral_indicator hs,
    setLIntegral_const,one_mul]
  simpa [S] using Choice.volume_near_le hL hz 0 (z-a)

/-- Both actual endpoints are checked. -/
def guard (L ζ : ℝ) (r : ℕ) : Fee L r where
  cost w a z := near L ζ (a-w 0) + near L ζ (z-w (Fin.last r))
  meas := by fun_prop
  per w a z u u' := by rw [near_per,near_per]

lemma guard_rate (hL : 0 < L) (hz : 0 < ζ) : (guard L ζ r).Rate (128*ζ^3) := by
  intro w a z
  have hm : Measurable fun x => near L ζ (a+x-w 0) := by fun_prop
  simp only [guard]
  rw [lintegral_add_left hm]
  refine (add_le_add (near_price hL hz a _) (near_price hL hz z _)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf

end Bulk.Scan

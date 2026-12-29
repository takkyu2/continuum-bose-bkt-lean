module

public import Bulk.RailBound
public import Bulk.PieceBoundsMask

/-! # The mask distribution obtained from a finite collection of physical choices -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Meter
open MeasureTheory Wire Classical Finset Bulk.Cubic FlagMix
open scoped ENNReal
variable {Ω : Type} [Fintype Ω] {k : ℕ} [NeZero k] {w : Ω → ℝ≥0∞}
    {v : Ω → ℝ} {Y : Ω → Mask k} {F : Finset (Vertex k)} {p q : ℝ}


def mix (v : Ω → ℝ) (Y : Ω → Mask k) : Measure (Mask k) :=
  ∑ i, ENNReal.ofReal (v i) • Measure.dirac (Y i)

omit [NeZero k] in
lemma law (hv : UnitLaw v) (Y : Ω → Mask k) : IsProbabilityMeasure (mix v Y) := by
  refine ⟨?_⟩
  simp only [mix,sum_apply,smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hv.nn i,hv.prob,ENNReal.ofReal_one]

lemma integral (hv : UnitLaw v) (Y : Ω → Mask k) (f : Mask k → ℝ) :
    ∫ m, f m ∂(mix v Y) = avg v (fun i => f (Y i)) := by
  rw [mix,integral_finsetSum_measure fun i _ =>
    (Integrable.of_finite (μ:=Measure.dirac (Y i))).smul_measure ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (hv.nn i),smul_eq_mul,integral_dirac]

lemma event (hv : UnitLaw v) (Y : Ω → Mask k) (P : Mask k → Prop) :
    (mix v Y).real {m | P m} = chance v (fun i => P (Y i)) := by
  simp only [measureReal_def,mix,sum_apply,smul_apply,smul_eq_mul]
  rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hv.nn i),Measure.dirac_apply]
  by_cases he : P (Y i) <;> simp [he]

end Bulk.Meter

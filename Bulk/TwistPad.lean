module

public import Gas.Bundles
public import Bulk.Layers

/-! # Sparse tests on a plane with arbitrary subprobability weights -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal

variable {n M : ℕ} [NeZero n] {p d : ℝ}

def erased (S : Finset (Planar.Edge n)) := {m : Planar.Mask n | ∀ e ∈ S, m e = true}

def padded (ν : Measure (Planar.Mask n)) (D : ℝ) :=
  ENNReal.ofReal D⁻¹ • (ν + ENNReal.ofReal (D - ν.real Set.univ) • Measure.dirac (fun _ => false))

variable {ν : Measure (Planar.Mask n)} [IsFiniteMeasure ν] {D : ℝ}

omit [NeZero n] in
lemma padded_prob (hD : 0 < D) (hm : ν.real Set.univ ≤ D) :
    IsProbabilityMeasure (padded ν D) := by
  refine ⟨?_⟩
  rw [padded,smul_apply,add_apply,smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,smul_eq_mul,mul_one]
  have he : ν Set.univ + ENNReal.ofReal (D - ν.real Set.univ) = ENNReal.ofReal D := by
    conv_lhs => lhs;rw [← ofReal_measureReal]
    rw [← ENNReal.ofReal_add measureReal_nonneg (sub_nonneg.mpr hm),add_sub_cancel]
  rw [he,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hD.ne',ENNReal.ofReal_one]

theorem padded_le (hD : 0 < D) (hm : ν.real Set.univ ≤ D)
    (hb : ∀ S : Finset (Planar.Edge n), ν.real (erased S) ≤ D * p^S.card)
    (B : Set (Planar.Mask n)) (h :
      ∀ (μ : Measure (Planar.Mask n)) [IsProbabilityMeasure μ], Planar.ErasureBound p μ →
        μ.real B ≤ d) : ν.real B ≤ D * d := by
  have := padded_prob hD hm
  have hs : Planar.ErasureBound p (padded ν D) := by
    intro S
    change (padded ν D).real (erased S) ≤ _
    rcases S.eq_empty_or_nonempty with rfl|⟨e,he⟩
    · simp [erased]
    have ha : (fun _ => false : Planar.Mask n) ∉ erased S := fun a => by simpa using a e he
    rw [Measure.real,padded,smul_apply,add_apply,smul_apply,
      Measure.dirac_apply' _ (Set.toFinite _).measurableSet,Set.indicator_of_notMem ha,
      smul_eq_mul,smul_eq_mul,mul_zero,add_zero,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),inv_mul_le_iff₀ hD]
    exact hb S
  rw [← inv_mul_le_iff₀ hD]
  refine le_trans ?_ (h _ hs)
  have ht : ENNReal.ofReal D⁻¹ * ν B ≤ padded ν D B := by
    rw [padded,smul_apply,add_apply,smul_eq_mul]
    exact mul_le_mul_right (le_add_right le_rfl) _
  simpa only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr hD.le)] using
    ENNReal.toReal_mono (measure_ne_top _ _) ht

end Bulk.Vector

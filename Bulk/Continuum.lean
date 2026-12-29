module

public import Bulk.Ratio
public import Bulk.SlabMean
import Bulk.Unfold

/-!
# The one-particle estimate in continuous time

Pass to the heat trace at fixed truncation.
-/

public section
open MeasureTheory Filter Topology
open scoped ENNReal Nat

namespace Bulk


theorem Insertion.fieldTrace_zero (v : Space → ℝ≥0∞) (L T : ℝ) (m n : ℕ) :
    fieldTrace v L T m n 0 = boseTrace L n (energy v L m) (1 / T) := by
  unfold fieldTrace
  congr 1
  funext X
  exact sub_zero _

namespace Soft

theorem torusPart_eq {v : Space → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (m j n : ℕ) :
    torusPart v L T m j n =
      ENNReal.ofReal (Slab.gridTrace L (1 / T) (energy v L m (ι := Fin n)) j) := by
  have he : gridPart v L T m j n = torusPart v L T m j n :=
    part_planeLegs_eq v hv hL (by positivity) m j n
  rw [← he]
  apply (ENNReal.mul_right_inj (Slab.factorial_ne_zero' n) (ENNReal.natCast_ne_top _)).mp
  rw [Slab.factorial_mul_gridPart, Slab.lintegral_legsWeight hv hL hT]

theorem canonical_pos {v : Space → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (m n : ℕ) : 0 < fieldTrace v L T m n 0 := by
  rw [Insertion.fieldTrace_zero]
  exact Slab.boseTrace_pos_of_nonneg hL (Slab.isPotential_energy hv L m)
    (Limit.energy_nonneg _ _ _) (one_div_pos.mpr hT)

theorem large {ρ c : ℝ} (hρ : 0 < ρ) (h : 1 / ρ < Real.exp (-c)) : Real.exp c < ρ := by
  rw [one_div, Real.exp_neg] at h
  exact (inv_lt_inv₀ hρ (Real.exp_pos _)).mp h

theorem scale_large {ρ c : ℝ} (hρ : 0 < ρ) (h : 1 / ρ < Real.exp (-c)) : c < 256 * ρ := by
  linarith [large hρ h, Real.add_one_le_exp c]

variable [ThermalWindow]

theorem scale_facts {M ρ T : ℝ} (hM : 1 ≤ M) (hρ : 0 < ρ) (h : 1 / ρ < 1 / (energyUnit * M))
    (hT : IsLow ρ T) : 0 < energyScale ρ ∧ T ≤ energyScale ρ ∧ M * energyScale ρ ≤ ρ := by
  have hunit := energyUnit_pos
  rw [div_lt_div_iff₀ hρ (by have := one_pos.trans_le hM; positivity)] at h
  unfold energyScale
  exact ⟨hunit, by linarith [hT.1, hT.2.1], by linarith⟩

end Soft
end Bulk

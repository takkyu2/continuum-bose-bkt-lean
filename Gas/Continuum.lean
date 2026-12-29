module

public import Gas.Ratio
public import BoseGas2D.Gas.SlabMean
import BoseGas2D.Gas.Unfold

/-!
# The one-particle estimate in continuous time

Pass to the heat trace at fixed truncation.
-/

public section
open MeasureTheory Filter Topology
open scoped ENNReal Nat

namespace BoseGas2D.Gas

theorem Insertion.fieldTrace_zero (v : ℝ → ℝ≥0∞) (L T : ℝ) (m n : ℕ) :
    fieldTrace v L T m n 0 = boseTrace L n (energy v L m) (1 / T) := by
  unfold fieldTrace
  congr 1
  funext X
  exact sub_zero _

namespace Disk

theorem torusPart_eq {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (m j n : ℕ) :
    torusPart v L T m j n =
      ENNReal.ofReal (Slab.gridTrace L (1 / T) (energy v L m (ι := Fin n)) j) := by
  have he : gridPart v L T m j n = torusPart v L T m j n :=
    part_planeLegs_eq v hv hL (by positivity) m j n
  rw [← he]
  apply (ENNReal.mul_right_inj (Slab.factorial_ne_zero' n) (ENNReal.natCast_ne_top _)).mp
  rw [Slab.factorial_mul_gridPart, Slab.lintegral_legsWeight hv hL hT]

theorem canonical_cost {ρ L T R : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T) (hR : 0 < R)
    (m n : ℕ) (hn : ((n + 1 : ℕ) : ℝ) ≤ R * ρ * L ^ 2) :
    fieldTrace (disk ρ) L T m n 0 ≤ insertionCost ρ T R * fieldTrace (disk ρ) L T m (n + 1) 0 := by
  have hv := measurable_disk ρ
  have hg (k : ℕ) : Tendsto (Slab.gridTrace L (1 / T) (energy (disk ρ) L m (ι := Fin k)))
      atTop (𝓝 (fieldTrace (disk ρ) L T m k 0)) := by
    rw [Insertion.fieldTrace_zero]
    exact Slab.tendsto_gridTrace hL (Slab.isPotential_energy hv L m) (Limit.energy_nonneg _ _ _)
      (one_div_pos.mpr hT)
  refine le_of_tendsto_of_tendsto' (hg n) ((hg (n + 1)).const_mul _) fun j => ?_
  have h := ratio_one hρ hL hT hR m j n hn
  rw [torusPart_eq hv hL hT, torusPart_eq hv hL hT,
    ← ENNReal.ofReal_mul (cost_pos hρ hT hR).le] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (cost_pos hρ hT hR).le
    (Slab.gridTrace_energy_pos hv hL hT m j).le)).mp h

theorem canonical_pos {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L)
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
  exact ⟨hunit, by linarith [hT.1, hT.2], by linarith⟩

end Disk
end BoseGas2D.Gas

module

public import Gas.WindSecond
public import Gas.Reversal
public import BoseGas2D.Gas.LimitLower

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas

/-- Exact Gibbs state at every positive temperature and volume. -/
theorem Disk.gibbs {ρ L T : ℝ} (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    (∀ X Y : Fin (n + 1) → Plane, HasSum
      (fun k => dyson (energy (disk ρ) L 1) k (1 / T) X Y) (planeKernel (disk ρ) L (1 / T) X Y) ∧
      Summable (fun k => |dyson (energy (disk ρ) L 1) k (1 / T) X Y|) ∧
      0 < planeKernel (disk ρ) L (1 / T) X Y ∧
      planeKernel (disk ρ) L (1 / T) X Y ≤ freeKernel (1 / T) X Y) ∧
    0 < (partitionFunction (disk ρ) L T (n + 1) 0).re ∧
    (∀ θ, (partitionFunction (disk ρ) L T (n + 1) θ).im = 0) ∧
    superfluidFraction (disk ρ) L T (n + 1) =
      L ^ 2 * T / (2 * (n + 1 : ℕ)) * (windingMass ρ L T (n + 1) /
        (partitionFunction (disk ρ) L T (n + 1) 0).re) ∧
    (0 ≤ superfluidFraction (disk ρ) L T (n + 1) ∧ superfluidFraction (disk ρ) L T (n + 1) ≤ 1) ∧
    (∀ x, (densityMatrix (disk ρ) L T n x x).re = (n + 1 : ℝ) / L ^ 2) ∧
    ∀ x y, (densityMatrix (disk ρ) L T n x y).im = 0 ∧
      0 ≤ (densityMatrix (disk ρ) L T n x y).re ∧ (densityMatrix (disk ρ) L T n x y).re ≤ (n + 1 : ℝ) / L ^ 2 := by
  refine ⟨Disk.dyson_sum hρ L (one_div_pos.mpr hT), Disk.partition_pos hρ hL hT _,
    Disk.real_partition hρ hL hT _, ?_, Disk.fraction_bounds hρ hL hT _,
    Disk.density_diag hρ hL hT n, Disk.density_bounds hρ hL hT n⟩
  rw [Limit.partitionFunction_zero (Disk.measurable_disk ρ) hL hT, Complex.ofReal_re]
  exact Limit.superfluidFraction_eq (Disk.measurable_disk ρ) hL hT _ (Disk.closed_pos hρ hL hT _)

end BoseGas2D.Gas

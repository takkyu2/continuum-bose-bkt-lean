module

public import Gas.Continuum
import Gas.CycleInsert

/-!
# A canonical estimate for a block of particles

The heat-trace prefactor grows only linearly in the length of the cycle.
The bound applies up to length ρ, in every mesh and at every truncation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace BoseGas2D.Gas.Disk
open LoopBounds

def cycleCost (ρ T : ℝ) (k : ℕ) : ℝ :=
  4 * Real.pi * (k * (1 / T)) * 8 * ρ * Real.exp (33 * k / T)

theorem cycleCost_pos {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    0 < cycleCost ρ T k := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold cycleCost
  positivity

theorem grid_cycle {ρ L T : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T)
    (m j n k : ℕ) (hk : 1 ≤ k) (hkρ : (k : ℝ) ≤ ρ) (hn : ((n + k : ℕ) : ℝ) ≤ 8 * ρ * L ^ 2) :
    torusPart (disk ρ) L T m j n ≤
      ENNReal.ofReal (cycleCost ρ T k) * torusPart (disk ρ) L T m j (n + k) := by
  have h := grid_short_cycles hρ hL hT (by norm_num : (0 : ℝ) < 8) le_rfl m j (n + k) k
    (by omega) hkρ hn
  have hl := (Finset.single_le_sum (f := _) (fun _ _ => zero_le)
    (Finset.mem_Icc.mpr (show 1 ≤ k ∧ k ≤ k from ⟨hk, le_rfl⟩))).trans h
  rw [Nat.add_sub_cancel] at hl
  have hprod : cycleCost ρ T k * cycleWeight ρ T 8 k = 1 := by
    have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
    unfold cycleWeight cycleCost
    rw [Real.exp_neg]
    field_simp
  refine le_trans ?_ (mul_le_mul_right hl (ENNReal.ofReal (cycleCost ρ T k)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (cycleCost_pos hρ hT hk).le, hprod, ENNReal.ofReal_one, one_mul]

theorem canonical_cycle {ρ L T : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T)
    (m n k : ℕ) (hk : 1 ≤ k) (hkρ : (k : ℝ) ≤ ρ) (hn : ((n + k : ℕ) : ℝ) ≤ 8 * ρ * L ^ 2) :
    fieldTrace (disk ρ) L T m n 0 ≤ cycleCost ρ T k * fieldTrace (disk ρ) L T m (n + k) 0 := by
  have hv := measurable_disk ρ
  have hg (k : ℕ) : Tendsto (Slab.gridTrace L (1 / T) (energy (disk ρ) L m (ι := Fin k)))
      atTop (𝓝 (fieldTrace (disk ρ) L T m k 0)) := by
    rw [Insertion.fieldTrace_zero]
    exact Slab.tendsto_gridTrace hL (Slab.isPotential_energy hv L m) (Limit.energy_nonneg _ _ _)
      (one_div_pos.mpr hT)
  refine le_of_tendsto_of_tendsto' (hg n) ((hg (n + k)).const_mul _) fun j => ?_
  have h := grid_cycle hρ hL hT m j n k hk hkρ hn
  rw [torusPart_eq hv hL hT, torusPart_eq hv hL hT,
    ← ENNReal.ofReal_mul (cycleCost_pos hρ hT hk).le] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (cycleCost_pos hρ hT hk).le
    (Slab.gridTrace_energy_pos hv hL hT m j).le)).mp h

end BoseGas2D.Gas.Disk

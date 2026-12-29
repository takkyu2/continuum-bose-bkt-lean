module

public import BoseGas2D.Gas.DiskArea
public import BoseGas2D.Gas.GridGas
import BoseGas2D.Gas.LoopBoundsChain
import BoseGas2D.Gas.LoopGasSplit

/-!
# The one-time marginal of a free cycle

Flatten the cycle into a single closed walk of duration k times the
inverse temperature. The marginal bound does not lose a factor of k.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace BoseGas2D.Gas.Disk
open LoopBounds

theorem cycle_mark {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (c : Fin k) (i : Fin (j + 1))
    {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w * f (w c i)
        ∂(Measure.pi fun _ => cellLegs L j) =
      pheat L (k * (j * h + h)) 0 * ∫⁻ x in cell L, f x := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero
    (show k * (j + 1) ≠ 0 by exact Nat.mul_ne_zero (by omega) (by omega))
  have ht : (d : ℝ) * h + h = k * (j * h + h) := by
    have hcast : (k : ℝ) * (j + 1) = d + 1 := by exact_mod_cast hd
    rw [← add_one_mul, ← hcast]
    ring
  unfold cellLegs
  rw [lintegral_links_blocks (hop L h) hd.symm (fun w => f (w c i))]
  simp only [← closed_eq, blocks]
  exact (closed_mark hL hh _ hf).trans (by rw [ht])

theorem cycle_mass {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    ∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w
        ∂(Measure.pi fun _ => cellLegs L j) =
      ENNReal.ofReal (L ^ 2) * pheat L (k * (j * h + h)) 0 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero
    (show k * (j + 1) ≠ 0 by exact Nat.mul_ne_zero (by omega) (by omega))
  have ht : (d : ℝ) * h + h = k * (j * h + h) := by
    have hcast : (k : ℝ) * (j + 1) = d + 1 := by exact_mod_cast hd
    rw [← add_one_mul, ← hcast]
    ring
  have he := lintegral_links_blocks (ν := volume.restrict (cell L)) (hop L h)
    hd.symm (fun _ => 1)
  simp only [mul_one, ← closed_eq] at he
  exact he.trans ((closed_mass hL hh d).trans (by rw [ht]))

theorem cycle_average {L h ρ : ℝ} (hL : 0 < L) (hh : 0 < h) (hρ : 0 < ρ)
    (m : ℕ) {j k : ℕ} (hk : 1 ≤ k) (c : Fin k) (y : Fin (j + 1) → Plane) :
    ∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w * ENNReal.ofReal (legEnergy (disk ρ) L h m (w c) y)
      ∂(Measure.pi fun _ => cellLegs L j) ≤
      (∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w ∂(Measure.pi fun _ => cellLegs L j)) *
        ENNReal.ofReal ((j * h + h) * Real.pi / (ρ * L ^ 2)) := by
  let D := fun w : Fin k → Fin (j + 1) → Plane => links (blockKernel (hop L h)) (finRotate k) w
  let I := fun i => (unitDisk L (y i)).indicator (1 : Plane → ℝ≥0∞)
  let a := ENNReal.ofReal (h * (1 / ρ))
  have hD : Measurable D := measurable_links (measurable_blockKernel _ _) _
  have hI : ∀ i, Measurable fun w : Fin k → Fin (j + 1) → Plane => D w * I i (w c i) :=
    fun i => hD.mul ((measurable_indicator_unitDisk L (y i)).comp ((measurable_pi_apply i).comp (measurable_pi_apply c)))
  have hpt (w : Fin k → Fin (j + 1) → Plane) :
      D w * ENNReal.ofReal (legEnergy (disk ρ) L h m (w c) y) ≤
        ∑ i, a * (D w * I i (w c i)) := by
    rw [legEnergy, ENNReal.ofReal_mul hh.le, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => ENNReal.toReal_nonneg), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hfin : min (disk ρ (torusNorm L (w c i - y i))) (m : ℝ≥0∞) ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top _))
    rw [ENNReal.ofReal_toReal hfin]
    refine (mul_le_mul_right (mul_le_mul_right (min_le_left _ _) _) _).trans_eq ?_
    dsimp only [a, I, disk]
    rw [ENNReal.ofReal_mul hh.le]
    by_cases hi : w c i ∈ unitDisk L (y i)
    · rw [ite_eq_left (show torusNorm L (w c i - y i) ≤ 1 from hi), indicator_of_mem hi,
        Pi.one_apply]
      ring
    · rw [ite_eq_right (show ¬ torusNorm L (w c i - y i) ≤ 1 from hi), indicator_of_notMem hi]
      simp
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun i _ => (hI i).const_mul a, cycle_mass hL hh hk]
  refine (Finset.sum_le_sum (g := fun _ => a * (pheat L (k * (j * h + h)) 0 *
    ENNReal.ofReal Real.pi)) fun i _ => ?_).trans_eq ?_
  · rw [lintegral_const_mul _ (hI i)]
    unfold D I
    rw [cycle_mark hL hh hk c i (measurable_indicator_unitDisk _ _)]
    exact mul_le_mul_right (mul_le_mul_right (lintegral_cell_unitDisk_le hL _) _) _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let q := pheat L (k * (j * h + h)) 0
  calc
    _ = q * (↑(j + 1 : ℕ) * a * ENNReal.ofReal Real.pi) := by unfold q; ring
    _ = q * (ENNReal.ofReal (L ^ 2) *
        ENNReal.ofReal ((j * h + h) * Real.pi / (ρ * L ^ 2))) := by
      congr 1
      unfold a
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      field_simp
    _ = _ := by unfold q; ring

end BoseGas2D.Gas.Disk

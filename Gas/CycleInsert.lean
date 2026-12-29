module

public import Gas.CycleSplit
public import Gas.CycleMark
public import Gas.Harmonic
public import Gas.Disk
import BoseGas2D.Gas.LegsBasic

/-!
# A lower bound summed over the length of a marked cycle

Different cycle lengths are disjoint terms of the exact partition
recursion. All estimates are uniform in the time mesh and truncation.
-/
public section
open MeasureTheory
open scoped ENNReal
namespace BoseGas2D.Gas.Disk
open LoopBounds

/-- Full insertion coefficient, with no restriction on the cycle length. -/
@[expose] noncomputable def cycleBase (ρ T R : ℝ) (k : ℕ) : ℝ :=
  (4 * Real.pi * (k * (1 / T)))⁻¹ * Real.exp (-(k ^ 2 / ρ + k * R * Real.pi) / T)

theorem cycleBase_pos {ρ T R : ℝ} {k : ℕ} (hT : 0 < T) (hk : 1 ≤ k) :
    0 < cycleBase ρ T R k := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold cycleBase
  positivity

theorem grid_cycle_base {ρ L T R : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T)
    (m j n k : ℕ) (hk : 1 ≤ k) (hn : (n : ℝ) ≤ R * ρ * L ^ 2) :
    ENNReal.ofReal (L ^ 2 * cycleBase ρ T R k) * torusPart (disk ρ) L T m j n ≤
      cycleTerm (cellLegs L j) (legKernel (periodicHeat L (1 / T / (j + 1 : ℝ))))
        (legEnergy (disk ρ) L (1 / T / (j + 1 : ℝ)) m) n k := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  let h := 1 / T / (j + 1 : ℝ)
  have hh : 0 < h := by unfold h; positivity
  have ht : (j : ℝ) * h + h = 1 / T := by
    rw [← add_one_mul]
    unfold h; field_simp
  let M := blockKernel (hop L h) (m := j + 1)
  have hM : Measurable (Function.uncurry M) := measurable_blockKernel _ _
  have hmass : (∫⁻ w, links M (finRotate k) w ∂Measure.pi fun _ => cellLegs L j) =
      ENNReal.ofReal (L ^ 2) * pheat L (k * (1 / T)) 0 := by
    rw [cycle_mass hL hh hk, ht]
  have hfin : (∫⁻ w, links M (finRotate k) w ∂Measure.pi fun _ => cellLegs L j) ≠ ∞ := by
    rw [hmass]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (pheat_ne_top hL (by positivity) _)
  have heE : ∀ w y : Fin (j + 1) → Plane, legEnergy (disk ρ) L h m w y ≤ (1 / T) / ρ := by
    intro w y
    simpa only [add_one_mul, ht] using leg_energy_le hρ hh.le L m w y
  have hstep := insert_cycle_term hM (measurable_legEnergy (measurable_disk ρ) L h m j)
    (legEnergy_nonneg _ _ hh.le m) (legEnergy_comm _ _ _ m) hk (by positivity) heE
    hfin (b := (j * h + h) * Real.pi / (ρ * L ^ 2)) (by positivity)
    (cycle_average hL hh hρ m hk) n
  rw [hmass, ht] at hstep
  unfold torusPart
  rw [legKernel_eq_blockKernel hL hh, cycleBase, ← mul_assoc (L ^ 2),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ hstep
  refine mul_le_mul_left (mul_le_mul' (mul_le_mul_right le_pheat_zero _)
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))) _
  rw [neg_div,neg_le_neg_iff]
  calc
    _ ≤ k ^ 2 * (1 / T / ρ) + k * (R * ρ * L ^ 2) * (1 / T * Real.pi / (ρ * L ^ 2)) := by
      gcongr
    _ = _ := by field_simp

theorem grid_cycle_term {ρ L T R : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T)
    (hR : 0 < R) (hR8 : R ≤ 8) (m j n k : ℕ) (hk : 1 ≤ k) (hkρ : (k : ℝ) ≤ ρ) (hn : ((n + k : ℕ) : ℝ) ≤ R * ρ * L ^ 2) :
    ENNReal.ofReal (R * ρ * L ^ 2) *
        (ENNReal.ofReal (cycleWeight ρ T R k) * torusPart (disk ρ) L T m j n) ≤
      cycleTerm (cellLegs L j) (legKernel (periodicHeat L (1 / T / (j + 1 : ℝ))))
        (legEnergy (disk ρ) L (1 / T / (j + 1 : ℝ)) m) n k := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hn' : (n : ℝ) ≤ R * ρ * L ^ 2 := (Nat.cast_le.mpr (Nat.le_add_right n k)).trans hn
  refine le_trans ?_ (grid_cycle_base hρ hL hT m j n k hk hn')
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have he : R * ρ * L ^ 2 * (T / (4 * Real.pi * R * ρ) * (k : ℝ)⁻¹) =
      L ^ 2 * (4 * Real.pi * (k * (1 / T)))⁻¹ := by field_simp
  rw [cycleWeight,← mul_assoc,he,cycleBase,← mul_assoc (L ^ 2)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [neg_div, neg_le_neg_iff]
  refine div_le_div_of_nonneg_right ?_ hT.le
  have hk1 : (k : ℝ)^2 / ρ ≤ k := (div_le_iff₀ hρ).mpr (by rw [sq]; gcongr)
  have hk2 : (k : ℝ) * R * Real.pi ≤ k * 8 * 4 := by gcongr; exact Real.pi_lt_four.le
  linarith only [hk1,hk2]

theorem grid_short_cycles {ρ L T R : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T)
    (hR : 0 < R) (hR8 : R ≤ 8) (m j n B : ℕ) (hB : B ≤ n) (hBρ : (B : ℝ) ≤ ρ)
    (hn : (n : ℝ) ≤ R * ρ * L ^ 2) :
    ∑ k ∈ Finset.Icc 1 B, ENNReal.ofReal (cycleWeight ρ T R k) *
      torusPart (disk ρ) L T m j (n - k) ≤ torusPart (disk ρ) L T m j n := by
  let h := 1 / T / (j + 1 : ℝ)
  let M := legKernel (periodicHeat L h) (j := j)
  let E := legEnergy (disk ρ) L h m (j := j)
  let P := fun n => torusPart (disk ρ) L T m j n
  have hM : Measurable (Function.uncurry M) :=
    measurable_legKernel (measurable_periodicHeat L (by unfold h; positivity)) j
  have hE : Measurable (Function.uncurry E) := measurable_legEnergy (measurable_disk ρ) L h m j
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr
    (by positivity : 0 < R * ρ * L ^ 2)).ne' ENNReal.ofReal_ne_top).mp
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 B, cycleTerm (cellLegs L j) M E (n - k) k := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨hk1, hkB⟩ := Finset.mem_Icc.mp hk
      exact grid_cycle_term hρ hL hT hR hR8 m j _ _ hk1
        ((Nat.cast_le.mpr hkB).trans hBρ) (by rw [Nat.sub_add_cancel (hkB.trans hB)]; exact hn)
    _ ≤ ∑ k ∈ Finset.Icc 1 n, cycleTerm (cellLegs L j) M E (n - k) k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hB)
        fun _ _ _ => zero_le
    _ = (n : ℝ≥0∞) * P n := sum_cycleTerm hM hE n
    _ ≤ _ := by
      rw [← ENNReal.ofReal_natCast]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hn) _

end BoseGas2D.Gas.Disk

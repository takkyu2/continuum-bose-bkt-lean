module

public import Bulk.Continuum
import Bulk.CycleMark
import Bulk.LegsBasic
import Gas.CycleSplit

/-!
# A canonical estimate for a block of particles

The heat-trace prefactor grows as the 3/2 power in the length of the cycle.
The bound applies up to length ρ, in every mesh and at every truncation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Bulk.Soft

variable [Profile]
open BoseGas2D.Gas
open Bulk.LoopBounds BoseGas2D.Gas.LoopBounds
open BoseGas2D.Gas.Disk (cycleTerm insert_cycle_term sum_cycleTerm)

def cycleCost (ρ T : ℝ) (k : ℕ) : ℝ :=
  (4 * Real.pi * (k * (1 / T))) ^ (3/2:ℝ) * 8 * ρ * Real.exp (129 * k / T)

theorem cycleCost_pos {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    0 < cycleCost ρ T k := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold cycleCost
  positivity

lemma strength_core {ρ : ℝ} (hρ : 0 < ρ) : strength (softCore ρ) ≤ 16 / ρ := by
  let L : ℝ := 5/2
  have hL : 0 < L := by norm_num [L]
  have h2 : 2 < L := by norm_num [L]
  have h := setLIntegral_mono' (μ := volume) (s := cell L) (f := fun x => pairValue (softCore ρ) L (x - 0))
    (g := fun _ => ENNReal.ofReal (1/ρ)) (Unfold.measurableSet_cell L) (fun x _ => local_bound h2 ρ (x-0))
  rw [pair_integral (repulsive hρ) hL, setLIntegral_const, Unfold.volume_cell hL,
    ← ENNReal.ofReal_mul (by positivity)] at h
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  refine h.trans ?_
  unfold L; field_simp; norm_num

theorem grid_cycle {ρ L T : ℝ} (hρ : 0 < ρ) (hside : 2 < L) (hT : 0 < T)
    (m j n k : ℕ) (hk : 1 ≤ k) (hkρ : (k : ℝ) ≤ ρ) (hn : ((n + k : ℕ) : ℝ) ≤ 8 * ρ * L ^ 3) :
    torusPart (softCore ρ) L T m j n ≤
      ENNReal.ofReal (cycleCost ρ T k) * torusPart (softCore ρ) L T m j (n + k) := by
  have hL : 0 < L := by linarith
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  let h := 1 / T / (j + 1 : ℝ)
  have hh : 0 < h := by unfold h; positivity
  have ht : (j : ℝ) * h + h = 1 / T := by
    rw [← add_one_mul]
    unfold h; field_simp
  let M := blockKernel (hop L h) (m := j + 1)
  have hM : Measurable (Function.uncurry M) := measurable_blockKernel _ _
  have hmass : (∫⁻ w, links M (finRotate k) w ∂Measure.pi fun _ => cellLegs L j) =
      ENNReal.ofReal (L ^ 3) * pheat L (k * (1 / T)) 0 := by
    rw [cycle_mass hL hh hk, ht]
  have hfin : (∫⁻ w, links M (finRotate k) w ∂Measure.pi fun _ => cellLegs L j) ≠ ∞ := by
    rw [hmass]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (pheat_ne_top hL (by positivity) _)
  have heE : ∀ w y : Fin (j + 1) → Space, legEnergy (softCore ρ) L h m w y ≤ (1 / T) / ρ := by
    intro w y
    simpa only [add_one_mul, ht] using leg_energy_le hρ hh.le hside m w y
  have hu := strength_nn (softCore ρ)
  have hstep := insert_cycle_term hM (measurable_legEnergy (measurable_core ρ) L h m j)
    (legEnergy_nonneg _ _ hh.le m) (legEnergy_comm _ _ _ m) hk (by positivity) heE
    hfin (b := (j * h + h) * strength (softCore ρ) / L ^ 3) (by positivity)
    (cycle_average (repulsive hρ) hL hh m hk) n
  rw [hmass, ht] at hstep
  let c := L ^ 3 * (4 * Real.pi * (k * (1/T))) ^ (-(3/2:ℝ)) * Real.exp (-(129 * k / T))
  have hc : 0 < c := by unfold c; positivity
  have hcoeff : ENNReal.ofReal c ≤ ENNReal.ofReal (L ^ 3) * pheat L (k * (1 / T)) 0 *
      ENNReal.ofReal (Real.exp (-(k ^ 2 * (1 / T / ρ) + k * n * (1 / T * strength (softCore ρ) / L ^ 3)))) := by
    have hn' : (n : ℝ) ≤ 8 * ρ * L ^ 3 := by push_cast at hn; linarith
    have hs := strength_core hρ
    unfold c
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (mul_le_mul_right le_pheat_zero _) (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.exp_le_exp, neg_le_neg_iff]
    calc
      _ ≤ (k : ℝ) * ρ * (1 / T / ρ) + k * (8 * ρ * L ^ 3) * (1 / T * (16 / ρ) / L ^ 3) := by
        rw [sq]; gcongr
      _ = _ := by field_simp; ring
  have he : c * cycleCost ρ T k = 8 * ρ * L ^ 3 := by
    unfold c cycleCost
    rw [Real.exp_neg,Real.rpow_neg (by positivity)]
    field_simp
  unfold torusPart
  rw [legKernel_eq_blockKernel hL hh]
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne'
    ENNReal.ofReal_ne_top).mp
  refine ((mul_le_mul_left hcoeff _).trans hstep).trans ?_
  have hE : Measurable (Function.uncurry (legEnergy (softCore ρ) L h m (j := j))) :=
    measurable_legEnergy (measurable_core ρ) L h m j
  have hterm := (Finset.single_le_sum (s := Finset.Icc 1 (n + k))
    (f := fun r => cycleTerm (cellLegs L j) M (legEnergy (softCore ρ) L h m) (n+k-r) r)
    (fun _ _ => zero_le) (Finset.mem_Icc.mpr ⟨hk, Nat.le_add_left k n⟩))
  rw [Nat.add_sub_cancel, sum_cycleTerm hM hE] at hterm
  rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, he]
  refine hterm.trans (mul_le_mul_left ?_ _)
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hn

theorem canonical_cycle {ρ L T : ℝ} (hρ : 0 < ρ) (hside : 2 < L) (hT : 0 < T)
    (m n k : ℕ) (hk : 1 ≤ k) (hkρ : (k : ℝ) ≤ ρ) (hn : ((n + k : ℕ) : ℝ) ≤ 8 * ρ * L ^ 3) :
    fieldTrace (softCore ρ) L T m n 0 ≤ cycleCost ρ T k * fieldTrace (softCore ρ) L T m (n + k) 0 := by
  have hL : 0 < L := by linarith
  have hv := measurable_core ρ
  have hg (k : ℕ) : Tendsto (Slab.gridTrace L (1 / T) (energy (softCore ρ) L m (ι := Fin k)))
      atTop (𝓝 (fieldTrace (softCore ρ) L T m k 0)) := by
    rw [Insertion.fieldTrace_zero]
    exact Slab.tendsto_gridTrace hL (Slab.isPotential_energy hv L m) (Limit.energy_nonneg _ _ _)
      (one_div_pos.mpr hT)
  refine le_of_tendsto_of_tendsto' (hg n) ((hg (n + k)).const_mul _) fun j => ?_
  have h := grid_cycle hρ hside hT m j n k hk hkρ hn
  rw [torusPart_eq hv hL hT, torusPart_eq hv hL hT,
    ← ENNReal.ofReal_mul (cycleCost_pos hρ hT hk).le] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (cycleCost_pos hρ hT hk).le
    (Slab.gridTrace_energy_pos hv hL hT m j).le)).mp h

end Bulk.Soft

module

public import Bulk.TagTransfer
import Gas.TagUpper
import all Gas.CycleSplit
import BoseGas2D.Gas.LoopGasSplit
import Bulk.LoopBoundsHeat
import BoseGas2D.Gas.LoopBoundsChain
import Bulk.LegsBasic

/-! # A free cycle bound, with the exact interacting partition function of the complement -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv
open scoped ENNReal Nat

open BoseGas2D.Gas (links part pairSum)
open BoseGas2D.Gas (measurable_links measurable_pairSum)
open BoseGas2D.Gas (orbit)
open BoseGas2D.Gas.Tag (sector sorted sector_map relabel mem size)
namespace Bulk.Tag
open BoseGas2D.Gas.Tag (drop)
open BoseGas2D.Gas.LoopBounds (blockKernel)
open Bulk.LoopBounds

variable {v : Space → ℝ≥0∞} {T L : ℝ} {k : ℕ}

def prefactor (T : ℝ) := (1 + traceUnit) * thermal T

theorem prefactor_pos (hT : 0 < T) : 0 < prefactor T :=
  mul_pos (add_pos_of_pos_of_nonneg one_pos traceUnit_nn) (thermal_pos hT)

theorem heat_bound (hL : max 1 (Real.sqrt (1/T)) ≤ L) (hT : 0 < T) {t : ℝ} (ht : 1 / T ≤ t) :
    pheat L t 0 ≤ ENNReal.ofReal (prefactor T) := by
  obtain ⟨hl,hs⟩ := max_le_iff.mp hL
  have hL' := one_pos.trans_le hl
  refine (pheat_zero_anti hL' (one_div_pos.mpr hT) ht).trans
    ((trace_bound hT hL' (Real.sqrt_le_iff.mp hs).2).trans (ENNReal.ofReal_le_ofReal ?_))
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (thermal_pos hT).le

theorem upper (hv : IsRepulsive v) (hL : max 1 (Real.sqrt (1/T)) ≤ L) (hT : 0 < T) (m j n : ℕ) (hk : 1 ≤ k) :
    term v L T m j n k ≤ ENNReal.ofReal (L ^ 3 * (prefactor T)) *
      torusPart v L T m j n := by
  have hL0 := one_pos.trans_le (le_trans (le_max_left _ _) hL)
  let h := 1 / T / (j + 1 : ℝ)
  have hh : 0 < h := by unfold h; positivity
  have ht : (j : ℝ) * h + h = 1 / T := by
    rw [← add_one_mul]
    unfold h; field_simp
  let M := blockKernel (hop L h) (m := j + 1)
  have hM : Measurable (Function.uncurry M) := measurable_blockKernel _ _
  have h := drop (ν := cellLegs L j) hM (measurable_legEnergy hv.measurable L h m j)
    (legEnergy_nonneg _ _ hh.le m) (legEnergy_comm _ _ _ m) n k
  rw [cycle_mass hL0 hh hk, ht] at h
  unfold term torusPart
  rw [legKernel_eq_blockKernel hL0 hh]
  refine h.trans (mul_le_mul_left ?_ _)
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (heat_bound hL hT (le_mul_of_one_le_left (by positivity)
    (show 1 ≤ (k : ℝ) by exact_mod_cast hk))) _

/-- A deterministic bound on the sum suffices at every mesh. -/
theorem by_series (hv : IsRepulsive v) (hL : max 1 (Real.sqrt (1/T)) ≤ L) (hT : 0 < T) {n : ℕ}
    {a f : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hf : ∀ k, 0 ≤ f k)
    (hr : ∀ m j k : ℕ, 1 ≤ k → k ≤ n+1 →
      torusPart v L T m j (n+1-k) ≤ ENNReal.ofReal (a k) *
        torusPart v L T m j (n+1))
    {C : ℝ} (hC : 0 ≤ C)
    (hs : L^3 * (prefactor T) * (∑ i ∈ Finset.range (n+1), f (i+1) * a (i+1)) ≤
      ((n+1 : ℕ) : ℝ) * C) :
    tagMean v L T n f ≤ C := by
  refine mean_le hv (one_pos.trans_le (le_trans (le_max_left _ _) hL)) hT hf hC fun m j => ?_
  let P := torusPart v L T m j
  let D := L ^ 3 * (prefactor T)
  have hp := prefactor_pos hT
  have hL0 := one_pos.trans_le (le_trans (le_max_left _ _) hL)
  have hD : 0 ≤ D := by unfold D; positivity
  have he := ENNReal.ofReal_le_ofReal hs
  rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (hf (i+1)) (ha (i+1))), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast] at he
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_left he (P (n+1)))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hh := hr m j (i+1) (by omega) (Finset.mem_range.mp hi)
  rw [Nat.add_sub_add_right] at hh
  have hx := (upper hv hL hT m j (n-i) (Nat.succ_pos i)).trans (mul_le_mul_right hh _)
  refine (mul_le_mul_right hx _).trans_eq ?_
  rw [ENNReal.ofReal_mul (hf _)]
  unfold D P
  ring

end Bulk.Tag

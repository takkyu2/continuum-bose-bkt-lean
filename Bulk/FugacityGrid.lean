module

public import Bulk.TagUpper
public import Bulk.FreeInsert
import Gas.TagUpper
import all Gas.CycleSplit
import BoseGas2D.Gas.LoopGasSplit
import Bulk.LoopBoundsHeat
import BoseGas2D.Gas.LoopBoundsChain
import Bulk.LegsBasic

/-! # Exact coefficient of a free return and a matching lower bound -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv
open scoped ENNReal Nat

open BoseGas2D.Gas (links part pairSum)
open BoseGas2D.Gas (measurable_links measurable_pairSum)
open BoseGas2D.Gas (orbit)
open BoseGas2D.Gas.Tag (sector sorted sector_map relabel mem size)
namespace Bulk.Fugacity
open Tag
open BoseGas2D.Gas.Tag (drop)
open BoseGas2D.Gas.LoopBounds (blockKernel)
open Bulk.LoopBounds

variable {v : Space → ℝ≥0∞} {T L : ℝ} {k : ℕ}

theorem upper_free (hv : IsRepulsive v) (hL : max 1 (Real.sqrt (1/T)) ≤ L) (hT : 0 < T) (m j n : ℕ) (hk : 1 ≤ k) :
    term v L T m j n k ≤ (ENNReal.ofReal (L ^ 3) * pheat L (k * (1/T)) 0) *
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
  exact h

def corrected (D I : ℝ) (k : ℕ) :=
  vacuum k * Real.exp (-((k:ℝ)^2 * (traceUnit^2 * I / vacuum k) + k * D * I))

def torus (L : ℝ) (k : ℕ) := (pheat L k 0).toReal

lemma corrected_pos {D I : ℝ} (hk : 1 ≤ k) : 0 < corrected D I k :=
  mul_pos (vacuum_pos hk) (Real.exp_pos _)

lemma sandwich (hv : IsRepulsive v) (hL : 1 ≤ L) {D : ℝ} (hD : 0 < D) (m j n : ℕ)
    (hk : 1 ≤ k) (hn : (n:ℝ) ≤ D * L ^ 3) :
    ENNReal.ofReal (L ^ 3 * corrected D (strength v) k) * torusPart v L 1 m j n ≤
        term v L 1 m j n k ∧
    term v L 1 m j n k ≤
      ENNReal.ofReal (L ^ 3 * torus L k) * torusPart v L 1 m j n := by
  have hl := one_pos.trans_le hL
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  constructor
  · have h := term_free hv hD hl one_pos (by nlinarith) m j n k hk
      (by simpa [thermal] using hn)
    rw [← mul_assoc,← ENNReal.ofReal_mul (by unfold thermal; positivity)] at h
    have he : D * thermal 1 * L^3 * freeWeight v D 1 k =
        L ^ 3 * corrected D (strength v) k := by
      simp only [thermal,Real.one_rpow,mul_one,freeWeight,Real.sqrt_one,corrected,selfCost]
      field_simp
    rw [he] at h
    exact h
  · have h := upper_free hv (by simpa using hL : max 1 (Real.sqrt (1/1)) ≤ L) one_pos m j n hk
    rw [torus,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal (pheat_ne_top hl hk' _)]
    simpa using h

end Bulk.Fugacity

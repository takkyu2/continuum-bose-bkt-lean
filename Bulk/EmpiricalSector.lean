module

public import Bulk.FugacityGrid
public import Bulk.EmpiricalJensen
import Bulk.LegsBasic

/-! # A single labelled permutation under addition of a cycle -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
open BoseGas2D.Gas (links)
namespace Bulk.Empirical
open Equiv Fugacity
open BoseGas2D.Gas.Tag (sector)
open Bulk.LoopBounds
open BoseGas2D.Gas.LoopBounds (blockKernel)

variable {v : Space → ℝ≥0∞}

theorem lower_grid (hv : IsRepulsive v) {r L T : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hT : 0 < T) (m j n k : ℕ) (σ : Perm (Fin n)) (hk : 1 ≤ k)
    {P : ℝ} (hP : 0 ≤ P)
    (hcap : pheat L (1/T) 0 ^ 2 * ENNReal.ofReal (strength v) ≤
        pheat L (k * (1/T)) 0 * ENNReal.ofReal (selfCost v k * P))
    (hn : (n : ℝ) ≤ r * thermal T * L ^ 3) :
    ENNReal.ofReal (r * thermal T * L ^ 3) *
        (ENNReal.ofReal (weightCap v r T P k) * sector (cellLegs L j) (legKernel (periodicHeat L (1 / T / (j + 1 : ℝ))))
          (legEnergy v L (1 / T / (j + 1 : ℝ)) m) σ) ≤
      sector (cellLegs L j) (legKernel (periodicHeat L (1 / T / (j + 1 : ℝ))))
        (legEnergy v L (1 / T / (j + 1 : ℝ)) m) (sumCongr (finRotate k) σ) := by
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
  have hu := strength_nn v
  have hc := selfCost_nn v hk
  have hp := thermal_pos hT
  have hz := vacuum_pos hk
  have hstep := lower hM (measurable_legEnergy hv.measurable L h m j)
    (legEnergy_nonneg _ _ hh.le m) (legEnergy_comm _ _ _ m) hk
    (mul_nonneg hc (mul_nonneg (by positivity) hP)) (self_average_bound hv hL hh m hk ht hP hcap)
    hfin (b := (j * h + h) * strength v / L ^ 3) (by positivity)
    (cycle_average hv hL hh m hk) σ
  rw [hmass, ht] at hstep
  rw [legKernel_eq_blockKernel hL hh,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ hstep
  have hq : r * thermal T * L ^ 3 * (vacuum k / r) =
      L ^ 3 * (vacuum k * thermal T) := by field_simp
  rw [weightCap,← mul_assoc,hq,← bare hT k, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (mul_le_mul' (mul_le_mul_right le_pheat_zero _)
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))) _
  rw [neg_le_neg_iff]
  calc
    _ ≤ k ^ 2 * (selfCost v k * (1/T * P)) + k * (r * thermal T * L ^ 3) *
        (1 / T * strength v / L ^ 3) := by gcongr
    _ = _ := by field_simp

def factor (v : Space → ℝ≥0∞) (L : ℝ) (m j : ℕ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (π : Perm ι) :=
  sector (cellLegs L j) (legKernel (periodicHeat L (1 / 1 / (j + 1 : ℝ))))
    (legEnergy v L (1 / 1 / (j + 1 : ℝ)) m) π

lemma sandwich {L D : ℝ} (hv : IsRepulsive v) (hL : 1 ≤ L) (hD : 0 < D)
    (m j n k : ℕ) (σ : Perm (Fin n)) (hk : 1 ≤ k) (hn : (n:ℝ) ≤ D * L ^ 3) :
    ENNReal.ofReal (L ^ 3 * corrected D (strength v) k) * factor v L m j σ ≤
        factor v L m j (sumCongr (finRotate k) σ) ∧
    factor v L m j (sumCongr (finRotate k) σ) ≤
      ENNReal.ofReal (L ^ 3 * torus L k) * factor v L m j σ := by
  have hl := one_pos.trans_le hL
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  constructor
  · have h := lower_grid hv hD hl one_pos m j n k σ hk (thermal_pos one_pos).le
      (return_cost one_pos hl (by nlinarith) hk)
      (by simpa [thermal] using hn)
    rw [weight_at_scale one_pos,← mul_assoc,← ENNReal.ofReal_mul (by unfold thermal; positivity)] at h
    have he : D * thermal 1 * L^3 * freeWeight v D 1 k =
        L ^ 3 * corrected D (strength v) k := by
      simp only [thermal,Real.one_rpow,mul_one,freeWeight,Real.sqrt_one,corrected,selfCost]
      field_simp
    rw [he] at h
    exact h
  · let h := 1 / 1 / (j + 1 : ℝ)
    have hh : 0 < h := by unfold h; positivity
    have ht : (j : ℝ) * h + h = 1 / 1 := by
      rw [← add_one_mul]
      unfold h; field_simp
    let M := blockKernel (hop L h) (m := j + 1)
    have hM : Measurable (Function.uncurry M) := measurable_blockKernel _ _
    have hu := upper (ν := cellLegs L j) hM (measurable_legEnergy hv.measurable L h m j)
      (legEnergy_nonneg _ _ hh.le m) (legEnergy_comm _ _ _ m) k σ
    rw [cycle_mass hl hh hk,ht] at hu
    unfold factor
    rw [legKernel_eq_blockKernel hl hh,torus,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal (pheat_ne_top hl hk' _)]
    simpa only [M,h,div_one,mul_one] using hu

end Bulk.Empirical

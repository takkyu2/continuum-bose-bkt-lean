module

public import Gas.OpenPass
public import Gas.HotMoments
import BoseGas2D.Gas.ConstantOrbital

/-! # Occupation floor at all temperatures and bounded correlation length at high temperature -/

public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.Disk
open LoopBounds Bath

variable {ρ L T : ℝ} {n : ℕ}

lemma moment_lower (hρ : 1 ≤ ρ) (hL : 1 ≤ L) (hT : 0 < T)
    (hge : ρ/2*L^2 ≤ ((n+1:ℕ):ℝ)) (hle : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^2) :
    step ρ T ≤ spatialMoment ρ L T n 0 := by
  have hL0 := one_pos.trans_le hL
  have ht := one_div_pos.mpr hT
  apply (ENNReal.ofReal_le_ofReal_iff (moment_nonneg hρ hL0 hT n 0)).mp
  rw [← row_lintegral hρ hL0 hT n 0,← mul_one (ENNReal.ofReal (step ρ T)),
    ← ConstantOrbital.lintegral_pheat hL0 ht 0,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← ofReal_periodicHeat hL0 ht,mul_comm,← ENNReal.ofReal_mul (periodicHeat_nonneg L ht _)]
  exact ENNReal.ofReal_le_ofReal (heat_floor hρ hL hT hge hle 0 y)

theorem heat_occupation (hρ : 1 ≤ ρ) (hT : 0 < T) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ L → ρ*L^2/2 ≤ n+1 → (n+1 : ℝ) ≤ 2*ρ*L^2 →
      b ≤ spatialMoment ρ L T n 0 ∧
      ∀ x y, periodicHeat L (1/T) (y-x) * b ≤ (densityMatrix (disk ρ) L T n x y).re := by
  refine ⟨step ρ T,step_pos (one_pos.trans_le hρ) hT,fun n L hL hge hle => ?_⟩
  have hl : ρ/2*L^2 ≤ ((n+1:ℕ):ℝ) := by push_cast; linarith
  have hu : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^2 := by simpa using hle
  exact ⟨moment_lower hρ hL hT hl hu,heat_floor hρ hL hT hl hu⟩

theorem normal_length (hρ : 1 ≤ ρ) (hT : 0 < T) (hq : insertionCost ρ T 2 < 1) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ L →
      ρ*L^2/2 ≤ n+1 → (n+1 : ℝ) ≤ 2*ρ*L^2 →
      b ≤ spatialMoment ρ L T n 0 ∧ spatialMoment ρ L T n 0 ≤ D ∧
      correlationLength ρ L T n ≤ D := by
  obtain ⟨b,hb,h⟩ := heat_occupation hρ hT
  obtain ⟨A,hA,h₀⟩ := normal_moments hρ hT two_pos hq 0
  obtain ⟨B,_,h₂⟩ := normal_moments hρ hT two_pos hq 2
  refine ⟨b,max A √(B/(4*b)),hb,lt_max_of_lt_left hA,fun n L hL hge hle => ?_⟩
  have hu : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^2 := by simpa using hle
  have hl := (h n L hL hge hle).1
  refine ⟨hl,le_max_of_le_left (h₀ n L hL hu),le_max_of_le_right ?_⟩
  have hpos := hb.trans_le hl
  apply Real.sqrt_le_sqrt
  exact (div_le_div_of_nonneg_right (h₂ n L hL hu) (by positivity :
    0 ≤ 4 * spatialMoment ρ L T n 0)).trans
      (div_le_div_of_nonneg_left ((moment_nonneg hρ (one_pos.trans_le hL) hT n 2).trans
        (h₂ n L hL hu)) (by positivity) (mul_le_mul_of_nonneg_left hl (by norm_num)))

end BoseGas2D.Gas.Disk

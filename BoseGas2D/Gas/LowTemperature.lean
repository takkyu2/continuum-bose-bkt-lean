-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the high-density unit disk project on Lean 4.36.0.
module

public import BoseGas2D.Gas.LowDefs
public import Gas.Disk
import Gas.ScaledLower
import Gas.Uniform
import BoseGas2D.Gas.LimitLower

/-!
# The low-temperature side of the transition

The high-density disk with a fixed density window.
-/

public section

namespace BoseGas2D.Gas

/-- The same grid gives a positive superfluid fraction and inverse-density power law. -/
theorem Disk.inverse_boxes (Θ : ℝ) :
    ∃ ρ₀ d a W C v L₀ : ℝ, 1 ≤ ρ₀ ∧ 0 < d ∧ 0 < a ∧ 0 < W ∧ 0 < C ∧ 0 < v ∧ 0 < L₀ ∧
      ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
        ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L ^ 2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 2 →
          0 < (partitionFunction (disk ρ) L T (n + 1) 0).re ∧
          a ≤ superfluidFraction (disk ρ) L T (n + 1) ∧
          ∀ x z : Plane, (densityMatrix (disk ρ) L T n x (x + z)).im = 0 ∧
            d * ρ * (1 + torusNorm L z) ^ (-(W/ρ)) ≤ (densityMatrix (disk ρ) L T n x (x + z)).re ∧
            (densityMatrix (disk ρ) L T n x (x + z)).re ≤ C * ρ * (1 + torusNorm L z) ^ (-(v*T/ρ)) := by
  letI : ThermalWindow := ⟨Θ⟩
  obtain ⟨ρ₀,d,a,W,La,hρ₀,hd,ha,hW,hLa,H⟩ := exists_grid_lower
  obtain ⟨ρ₁,C,v,Lb,_,hC,hv',_,HU⟩ := uniform_grid_upper
  refine ⟨max ρ₀ ρ₁,d,a,W,C,v,max La Lb,le_max_of_le_left hρ₀,hd,ha,hW,hC,hv',
    lt_max_of_lt_left hLa,fun ρ hρs T ht => ?_⟩
  obtain ⟨hρ',hρ''⟩ := max_le_iff.mp hρs
  have hρ1 := hρ₀.trans hρ'
  have hρ : 0 < ρ := one_pos.trans_le hρ1
  have hT := ht.1
  have hv := Disk.repulsive hρ
  have Hlow := H ρ hρ' T (low_of_le hT ht.2)
  have Hup := HU ρ hρ'' T (low_of_le hT ht.2)
  intro n L hL hge hle
  obtain ⟨hL1,hL2⟩ := max_le_iff.mp hL
  have hL0 := hLa.trans_le hL1
  have hpos := Disk.partition_pos hρ1 hL0 hT (n + 1)
  refine ⟨hpos, ?_, fun x z => ?_⟩
  · refine le_trans ?_ (le_superfluidFraction_of_grid hv hL0 hT (n + 1)
      (c := 4*ρ*a/T) (by positivity) hpos fun m hm => ?_)
    · push_cast
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hle ha.le]
    obtain ⟨p₀,hp⟩ := Hlow L m n hL1 hm hge hle
    exact ⟨p₀, fun p hp' => (hp p hp').1⟩
  · have hz : 0 ≤ torusNorm L z := Real.iInf_nonneg fun u => norm_nonneg _
    have hl := le_densityMatrix_of_grid hv hL0 hT n x (x + z)
      (c := d * ρ * (1 + torusNorm L z) ^ (-(W/ρ) : ℝ)) (by positivity) hpos fun m hm => by
        obtain ⟨p₀, hp⟩ := Hlow L m n hL1 hm hge hle
        exact ⟨p₀, fun p hp' => (hp p hp').2 x z⟩
    have hu := densityMatrix_le_of_dyadic hv hL0 hT n x (x + z)
      (B := C * ρ * (1 + torusNorm L z) ^ (-(v*T/ρ))) (by positivity) hpos fun m hm => by
        obtain ⟨p₀, hp⟩ := Hup L m n hL2 hm hle
        exact ⟨p₀, fun p hp' => hp p hp' x z⟩
    exact ⟨hl.1, hl.2, hu.2.2⟩

theorem Disk.inverse_finite (Θ : ℝ) :
    ∃ ρ₀ d a W C v : ℝ, 1 ≤ ρ₀ ∧ 0 < d ∧ 0 < a ∧ 0 < W ∧ 0 < C ∧ 0 < v ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ : ℝ, 0 < L₀ ∧
        ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L ^ 2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 2 →
          0 < (partitionFunction (disk ρ) L T (n + 1) 0).re ∧
          a ≤ superfluidFraction (disk ρ) L T (n + 1) ∧
          ∀ x z : Plane, (densityMatrix (disk ρ) L T n x (x + z)).im = 0 ∧
            d * ρ * (1 + torusNorm L z) ^ (-(W/ρ)) ≤ (densityMatrix (disk ρ) L T n x (x + z)).re ∧
            (densityMatrix (disk ρ) L T n x (x + z)).re ≤ C * ρ * (1 + torusNorm L z) ^ (-(v*T/ρ)) := by
  obtain ⟨ρ₀,d,a,W,C,v,L₀,hρ₀,hd,ha,hW,hC,hv,hL₀,H⟩ := inverse_boxes Θ
  exact ⟨ρ₀,d,a,W,C,v,hρ₀,hd,ha,hW,hC,hv,fun ρ hρ T ht => ⟨L₀,hL₀,H ρ hρ T ht⟩⟩

/-- The exponent and the absolute stiffness bound can be prescribed first.
The density threshold is independent of the temperature and volume. -/
theorem Disk.low_finite (Θ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) {A : ℝ} (hA : 0 < A) :
    ∃ ρ₀ d a : ℝ, 1 ≤ ρ₀ ∧ 0 < d ∧ 0 < a ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ C ν L₀ : ℝ, 0 < C ∧ 0 < ν ∧ 0 < L₀ ∧
        ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L ^ 2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 2 →
          0 < (partitionFunction (disk ρ) L T (n + 1) 0).re ∧
          max a (A / ρ) ≤ superfluidFraction (disk ρ) L T (n + 1) ∧
          ∀ x z : Plane, (densityMatrix (disk ρ) L T n x (x + z)).im = 0 ∧
            d * ρ * (1 + torusNorm L z) ^ (-σ) ≤ (densityMatrix (disk ρ) L T n x (x + z)).re ∧
            (densityMatrix (disk ρ) L T n x (x + z)).re ≤ C * (1 + torusNorm L z) ^ (-ν) := by
  obtain ⟨ρ₀,d,a,W,C,v,hρ₀,hd,ha,hW,hC,hv,H⟩ := inverse_finite Θ
  refine ⟨max ρ₀ (max (A/a) (W/σ)),d,a,le_max_of_le_left hρ₀,hd,ha,fun ρ hρ' T ht => ?_⟩
  obtain ⟨hρ1,hAρ,hWρ⟩ := (show ρ₀ ≤ ρ ∧ A/a ≤ ρ ∧ W/σ ≤ ρ by simpa only [max_le_iff] using hρ')
  have hρ := (one_pos.trans_le hρ₀).trans_le hρ1
  have hA' : A/ρ ≤ a := by rw [div_le_iff₀ hρ,mul_comm]; exact (div_le_iff₀ ha).mp hAρ
  have hW' : W/ρ ≤ σ := by rw [div_le_iff₀ hρ,mul_comm]; exact (div_le_iff₀ hσ).mp hWρ
  have hT := ht.1
  obtain ⟨L₀,hL₀,H'⟩ := H ρ hρ1 T ht
  refine ⟨C*ρ,v*T/ρ,L₀,mul_pos hC hρ,by positivity,hL₀,fun n L hL hge hle => ?_⟩
  obtain ⟨hpos,hs,hg⟩ := H' n L hL hge hle
  refine ⟨hpos,by rw [max_eq_left hA']; exact hs,fun x z => ?_⟩
  obtain ⟨hi,hl,hu⟩ := hg x z
  have hz : 0 ≤ torusNorm L z := Real.iInf_nonneg fun u => norm_nonneg _
  exact ⟨hi,(mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (le_add_of_nonneg_right hz) (neg_le_neg hW')) (by positivity)).trans hl,hu⟩

/-- A density window of half the target density suffices. -/
theorem Disk.window {ρ L : ℝ} {n : ℕ} (hρ : 0 < ρ) (hL : 0 < L)
    (hn : |((n + 1 : ℕ) : ℝ) / L ^ 2 - ρ| ≤ ρ / 2) :
    ρ * L ^ 2 / 2 ≤ n + 1 ∧ (n + 1 : ℝ) ≤ 2 * ρ * L ^ 2 := by
  have hLsq : 0 < L ^ 2 := by positivity
  rw [abs_le] at hn
  have hdiv : ((n + 1 : ℕ) : ℝ) / L ^ 2 * L ^ 2 = n + 1 := by
    rw [div_mul_cancel₀ _ hLsq.ne']; push_cast; rfl
  constructor
  · nlinarith [hn.1]
  · nlinarith [hn.2, mul_pos hρ hLsq]

theorem Disk.low_temperature (Θ : ℝ) :
    ∃ ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ → IsSuperfluidPhase (disk ρ) ρ T := by
  obtain ⟨ρ₀, d, a, hρ₀, hd, ha, H⟩ := low_finite Θ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (A := 1) one_pos
  refine ⟨ρ₀, hρ₀, fun ρ hρ' T ht => ?_⟩
  have hρ : 0 < ρ := one_pos.trans_le (hρ₀.trans hρ')
  have hT := ht.1
  obtain ⟨C, ν, L₀, hC, hν, hL₀, h⟩ := H ρ hρ' T ht
  refine ⟨max a (1 / ρ), d * ρ, C, 1 / 2, ν, ρ / 2, L₀, by positivity, mul_pos hd hρ, hC, by norm_num, hν,
    by positivity, hL₀, fun n L hL hn => ?_⟩
  obtain ⟨ha, hb⟩ := window hρ (hL₀.trans_le hL) hn
  exact h n L hL ha hb

end BoseGas2D.Gas

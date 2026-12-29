module

public import Mathlib

/-!
# The harmonic gain from short cycles in two dimensions

All scales appearing in the scalar criterion are fixed before the volume.
-/
@[expose] public section
noncomputable section
namespace BoseGas2D.Gas.Disk

def cycleWeight (ρ T R : ℝ) (k : ℕ) : ℝ :=
  T / (4 * Real.pi * R * ρ) * (k : ℝ)⁻¹ * Real.exp (-(33 * k / T))

theorem cycleWeight_nonneg {ρ T R : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hR : 0 < R) (k : ℕ) :
    0 ≤ cycleWeight ρ T R k := by unfold cycleWeight; positivity

theorem weight_lower {ρ T R : ℝ} {B : ℕ}
    (hρ : 0 < ρ) (hT : 0 < T) (hR : 0 < R) :
    (T - 34 * B) / (4 * Real.pi * R * ρ) * harmonic B ≤
      ∑ k ∈ Finset.Icc 1 B, cycleWeight ρ T R k * Real.exp (-(1 / T) * k) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : (k : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
  have h : T - 34 * B ≤ T * Real.exp (-(33 * k / T) + -(1 / T) * k) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hT.le)
    rw [show T * (-(33 * k / T) + -(1 / T) * k + 1) = T - 34 * k by field_simp; ring]
    linarith
  rw [Rat.cast_inv, Rat.cast_natCast, cycleWeight, mul_assoc _ (Real.exp _) _, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (by positivity :
    0 ≤ 4 * Real.pi * R * ρ)) (by positivity : 0 ≤ (k : ℝ)⁻¹)).trans_eq ?_
  ring

/-- The scalar criterion after choosing the cutoff B and the density window R. -/
theorem many_weights {ρ T u : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hu : 1 ≤ u)
    (hlog : Real.log ρ = u)
    (h : 4 * Real.pi * ρ ≤ T * (u - 2 * Real.log u - 4)) :
    ∃ (B : ℕ) (R : ℝ), (B : ℝ) ≤ ρ ∧ 1 < R ∧ R ≤ 8 ∧
      1 ≤ ∑ k ∈ Finset.Icc 1 B, cycleWeight ρ T R k * Real.exp (-(1 / T) * k) := by
  let B := ⌊ρ / u ^ 2⌋₊
  let R := 1 + 1 / u
  have hu0 : 0 < u := one_pos.trans_le hu
  have hR : 1 < R := lt_add_of_pos_right _ (by positivity)
  have hr := one_pos.trans hR
  have hR' : R ≤ 8 := by unfold R; linarith [(one_div_le_one_div_of_le one_pos hu)]
  have hB : (B : ℝ) ≤ ρ / u ^ 2 := Nat.floor_le (by positivity)
  have hB' : (B : ℝ) ≤ ρ := hB.trans (div_le_self hρ.le (one_le_pow₀ hu))
  have hD : u - 2 * Real.log u ≤ harmonic B := by
    have hh := log_le_harmonic_floor (ρ / u ^ 2) (by positivity)
    rw [Real.log_div hρ.ne' (by positivity), Real.log_pow, hlog, Nat.cast_ofNat] at hh
    exact hh
  have hD' : u - 2 * Real.log u ≤ u := sub_le_self _ (mul_nonneg (by norm_num) (Real.log_nonneg hu))
  have hp := Real.pi_gt_three
  have hpρ := mul_lt_mul_of_pos_right hp hρ
  have ht : 4 * Real.pi * ρ ≤ T * u :=
    h.trans (mul_le_mul_of_nonneg_left (by linarith) hT.le)
  have hb : 34 * B * u ≤ 3 * T := by
    apply le_of_mul_le_mul_right _ hu0
    rw [le_div_iff₀ (by positivity)] at hB
    linarith
  have hbT : 0 ≤ T - 34 * B := by
    have hu4 : 4 < u := by
      have hpos := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) hT.le
      linarith
    nlinarith [show 0 ≤ (B : ℝ) by positivity]
  refine ⟨B, R, hB', hR, hR', le_trans ?_ (weight_lower hρ hT (one_pos.trans hR))⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (div_nonneg hbT (by positivity)))
  rw [div_mul_eq_mul_div, one_le_div (by positivity)]
  have hmargin : 4 * Real.pi * R * ρ ≤ 4 * Real.pi * ρ + T := by
    rw [show 4 * Real.pi * R * ρ = 4 * Real.pi * ρ + (4 * Real.pi * ρ) / u by unfold R; ring]
    exact add_le_add le_rfl ((div_le_iff₀ hu0).mpr ht)
  linarith [mul_le_mul_of_nonneg_left hD' (by positivity : 0 ≤ 34 * (B : ℝ))]

end BoseGas2D.Gas.Disk

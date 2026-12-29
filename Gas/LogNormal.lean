module

public import BoseGas2D.Gas.HighTemperature
import Gas.Renewal
import Gas.CycleInsert

/-!
# Normal phase at temperatures of order ρ / log ρ

This uses a lower sum over actual cycles in the same canonical gas.
Only the proof cutoff and the width of the density window depend on ρ.
-/

public section
namespace BoseGas2D.Gas.Disk

theorem log_ratio {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hu : 1 ≤ Real.log ρ)
    (h : 4 * Real.pi * ρ ≤ T * (Real.log ρ - 2 * Real.log (Real.log ρ) - 4)) :
    ∃ R D : ℝ, 1 < R ∧ 0 < D ∧
      ∀ L : ℝ, 1 ≤ L → ∀ m j N : ℕ, (N : ℝ) ≤ R * ρ * L ^ 2 → ∀ i ≤ N,
        torusPart (disk ρ) L T m j (N-i) ≤ ENNReal.ofReal (D * Real.exp (-(1 / T) * i)) *
          torusPart (disk ρ) L T m j N := by
  obtain ⟨B, R, hBρ, hR, hR8, hmass⟩ := many_weights hρ hT hu rfl h
  have hR0 := one_pos.trans hR
  have hq := cost_pos hρ hT hR0
  have hr (L : ℝ) (hL : 1 ≤ L) (m j N : ℕ) (hN : (N : ℝ) ≤ R * ρ * L ^ 2)
      (i : ℕ) (hi : i ≤ N) :
      torusPart (disk ρ) L T m j (N - i) ≤
        ENNReal.ofReal (headCost (insertionCost ρ T R) (1 / T) B * Real.exp (-(1 / T) * i)) *
          torusPart (disk ρ) L T m j N := by
    have hL0 := one_pos.trans_le hL
    have hn (n : ℕ) (hn : n ≤ N) : (n : ℝ) ≤ R * ρ * L ^ 2 := (Nat.cast_le.mpr hn).trans hN
    exact renewal_ratio (P := torusPart (disk ρ) L T m j) hq
      (fun k _ => cycleWeight_nonneg hρ hT hR0 k) hmass
      (fun n hn' hb => grid_short_cycles hρ hL0 hT hR0 hR8 m j n B hb hBρ (hn _ hn'))
      (fun n hn' => ratio_many hρ hL0 hT hR0 m j n (hn _ hn')) i N le_rfl hi
  exact ⟨R, _, hR, headCost_pos _ _ _, hr⟩

theorem log_normal_raw {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hu : 1 ≤ Real.log ρ)
    (h : 4 * Real.pi * ρ ≤ T * (Real.log ρ - 2 * Real.log (Real.log ρ) - 4)) :
    IsNormalPhase (disk ρ) ρ T := by
  obtain ⟨R,D,hR,hD,hr⟩ := log_ratio hρ hT hu h
  obtain ⟨C, c, hC, hc, hb⟩ := high_of_ratio hρ hT hD (by positivity) hr
  refine ⟨C, c, (R - 1) * ρ, 1, hC, hc, mul_pos (by linarith) hρ, one_pos, fun n L hL hn =>
    hb n L hL ?_⟩
  have : 0 < L := one_pos.trans_le hL
  exact (div_le_iff₀ (by positivity : 0 < L ^ 2)).mp (by linarith [(abs_le.mp hn).2])

theorem denom_pos {u : ℝ} (hu : 10 ≤ u) : 0 < u - 2 * Real.log u - 4 := by
  have hu0 : 0 < u := by linarith
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 4)
  rw [Real.log_div hu0.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

/-- An explicit improvement on the one-cycle normal interval. -/
theorem log_normal {ρ : ℝ} (hρ : Real.exp 10 ≤ ρ) :
    (∀ T, 4 * Real.pi * ρ / (Real.log ρ - 2 * Real.log (Real.log ρ) - 4) ≤ T →
      IsNormalPhase (disk ρ) ρ T) ∧
    upperEndpoint (disk ρ) ρ ≤
      ((4 * Real.pi * ρ / (Real.log ρ - 2 * Real.log (Real.log ρ) - 4) : ℝ) : EReal) := by
  have hρ0 := (Real.exp_pos _).trans_le hρ
  have hu := (Real.le_log_iff_exp_le hρ0).mpr hρ
  have hD := denom_pos hu
  have hv : 0 < 4 * Real.pi * ρ / (Real.log ρ - 2 * Real.log (Real.log ρ) - 4) := by positivity
  have hn (T : ℝ) (ht : 4 * Real.pi * ρ / (Real.log ρ - 2 * Real.log (Real.log ρ) - 4) ≤ T) :=
    log_normal_raw hρ0 (hv.trans_le ht) (by linarith) ((div_le_iff₀ hD).mp ht)
  exact ⟨hn, sInf_le ⟨_, rfl, hv, fun T ht => hn T ht.le⟩⟩

/-- The limsup coefficient is at most 4π. -/
theorem upper_scale {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ : ℝ, 1 < ρ₀ ∧ ∀ ρ ≥ ρ₀,
      upperEndpoint (disk ρ) ρ ≤ (((4 * Real.pi + ε) * ρ / Real.log ρ : ℝ) : EReal) := by
  let M := 4 * (4 * Real.pi + ε) / ε
  have hM : 0 < M := by unfold M; positivity
  have hMε : M * ε = 4 * (4 * Real.pi + ε) := div_mul_cancel₀ _ hε.ne'
  let r := max 10 (M * (2 * M + 4))
  have hr : 10 ≤ r := le_max_left _ _
  refine ⟨Real.exp r, Real.one_lt_exp_iff.mpr (by linarith), fun ρ hρ => ?_⟩
  have hρ0 := (Real.exp_pos _).trans_le hρ
  let u := Real.log ρ
  have hu : r ≤ u := (Real.le_log_iff_exp_le hρ0).mpr hρ
  have hu1 := hr.trans hu
  have hu0 : 0 < u := by linarith
  have hU : 2 * M + 4 ≤ u / M := by
    rw [le_div_iff₀ hM, mul_comm]
    exact (le_max_right _ _).trans hu
  have hl : Real.log u ≤ u / M + M := by
    have h := Real.log_le_sub_one_of_pos (div_pos hu0 hM)
    rw [Real.log_div hu0.ne' hM.ne'] at h
    linarith [Real.log_le_sub_one_of_pos hM]
  have he : (4 * Real.pi + ε) * (2 * Real.log u + 4) ≤ ε * u := by
    refine (mul_le_mul_of_nonneg_left (show 2 * Real.log u + 4 ≤ 4 * (u / M) by linarith)
      (by positivity : 0 ≤ 4 * Real.pi + ε)).trans_eq ?_
    rw [← mul_assoc, mul_comm (4 * Real.pi + ε), ← hMε]
    field_simp
  refine (log_normal ((Real.exp_le_exp.mpr hr).trans hρ)).2.trans (EReal.coe_le_coe_iff.mpr ?_)
  rw [div_le_div_iff₀ (denom_pos hu1) hu0]
  change 4 * Real.pi * ρ * u ≤ (4 * Real.pi + ε) * ρ * (u - 2 * Real.log u - 4)
  linarith [mul_le_mul_of_nonneg_right he hρ0.le]

end BoseGas2D.Gas.Disk

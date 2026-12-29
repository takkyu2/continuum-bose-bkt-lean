module

public import Gas.TagFixed

/-! # Cycles of the symmetric group in the physical partition function -/

public section
namespace BoseGas2D.Gas

theorem Disk.cycle_floor {ρ T : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T)
    (n k : ℕ) (L : ℝ) (hL : 1 ≤ L) (hn : ρ/2 * L^2 ≤ ((n+1 : ℕ) : ℝ))
    (hN : ((n+1 : ℕ) : ℝ) ≤ 2 * ρ * L^2) (hk : 1 ≤ k) (hkn : k ≤ n+1) :
    ((4 * Real.pi * (k * (1 / T)))⁻¹ * Real.exp (-(k^2 / ρ + k * 2 * Real.pi) / T)) /
      (2 * ρ * ((1 + 8 * (T+1)/ρ) * Real.exp 1)^k) ≤
      tagMean ρ L T n (fun l => if l = k then 1 else 0) := by
  exact length_lower hρ hT n k L hL hn hN hk hkn

theorem Disk.cycles_normal {ρ T : ℝ} (hρ : Real.exp 10 ≤ ρ)
    (h : 4 * Real.pi * ρ / (Real.log ρ - 2 * Real.log (Real.log ρ) - 4) ≤ T) :
    ∃ R C : ℝ, 1 < R ∧ 0 < C ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ L →
      ρ/2 * L^2 ≤ ((n+1 : ℕ) : ℝ) → ((n+1 : ℕ) : ℝ) ≤ R * ρ * L^2 →
      tagMean ρ L T n (fun k => Real.exp (1 / T / 2 * k)) ≤ C ∧
      ∀ d : ℕ, (d : ℝ) * Real.exp (1 / T / 2 * d) * boseMean ρ L T (n+1)
        (fun π _ => if ∃ i, d ≤ (orbit π i).card then 1 else 0) ≤ ((n+1 : ℕ) : ℝ) * C := by
  obtain ⟨R,C,hR,hC,hb⟩ := tag_normal hρ h
  have hρ1 := (Real.one_le_exp (by norm_num)).trans hρ
  have hρ0 := one_pos.trans_le hρ1
  have hD := denom_pos ((Real.le_log_iff_exp_le hρ0).mpr hρ)
  have hT : 0 < T := lt_of_lt_of_le (by positivity) h
  refine ⟨R,C,hR,hC,fun n L hL hn hN => ⟨hb n L hL hn hN,fun d => ?_⟩⟩
  exact (Tag.event hρ1 (one_pos.trans_le hL) hT n d (by positivity : 0 ≤ 1 / T / 2)).trans
    (mul_le_mul_of_nonneg_left (hb n L hL hn hN) (Nat.cast_nonneg _))

end BoseGas2D.Gas

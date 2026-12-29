module

public import Gas.TagUpper
public import Gas.LogNormal

/-! # Uniform exponential moment in the normal interval -/

public section
open scoped ENNReal
namespace BoseGas2D.Gas
namespace Tag

theorem exp_series {c D : ℝ} (hc : 0 < c) (hD : 0 < D) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), Real.exp (c/2 * ((i+1 : ℕ) : ℝ)) *
      (D * Real.exp (-c * ((i+1 : ℕ) : ℝ)))) ≤ D * (1 - Real.exp (-c/2))⁻¹ := by
  have he : Real.exp (-c/2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx := (summable_geometric_of_lt_one (Real.exp_pos _).le he).sum_le_tsum
    (Finset.range (n+1)) (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one (Real.exp_pos _).le he] at hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx hD.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm,← Real.exp_add,← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD.le
  push_cast
  linarith

/-- The subcritical canonical ratio estimate controls the *actual* cycle of a tagged particle. -/
theorem moment {ρ T R D c : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T) (hD : 0 < D) (hc : 0 < c)
    (hr : ∀ L : ℝ, 1 ≤ L → ∀ m j N : ℕ, (N : ℝ) ≤ R * ρ * L ^ 2 → ∀ i ≤ N,
      torusPart (disk ρ) L T m j (N-i) ≤ ENNReal.ofReal (D * Real.exp (-c * i)) *
        torusPart (disk ρ) L T m j N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ L →
      ρ/2 * L^2 ≤ ((n+1 : ℕ) : ℝ) → ((n+1 : ℕ) : ℝ) ≤ R * ρ * L^2 →
      tagMean ρ L T n (fun k => Real.exp (c/2 * k)) ≤ C := by
  let A := D * (1 - Real.exp (-c/2))⁻¹
  have he : 0 < 1 - Real.exp (-c/2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hA : 0 < A := by unfold A; positivity
  have hρ0 := one_pos.trans_le hρ
  let C := 2 * (4 * (T+1)) * A / ρ
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun n L hL hn hN => by_series hρ hL hT
    (a := fun k => D * Real.exp (-c * k)) (fun _ => by positivity)
    (fun _ => by positivity) (fun m j _ _ hi => hr L hL m j _ hN _ hi) hC.le ?_⟩
  refine (mul_le_mul_of_nonneg_left (exp_series hc hD n) (by positivity :
    0 ≤ L^2 * (4 * (T+1)))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn hC.le)
  unfold C A
  exact le_of_eq (by field_simp)

end Tag

theorem Disk.tag_normal {ρ T : ℝ} (hρ : Real.exp 10 ≤ ρ)
    (h : 4 * Real.pi * ρ / (Real.log ρ - 2 * Real.log (Real.log ρ) - 4) ≤ T) :
    ∃ R C : ℝ, 1 < R ∧ 0 < C ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ L →
      ρ/2 * L^2 ≤ ((n+1 : ℕ) : ℝ) → ((n+1 : ℕ) : ℝ) ≤ R * ρ * L^2 →
      tagMean ρ L T n (fun k => Real.exp (1 / T / 2 * k)) ≤ C := by
  have hρ0 := (Real.exp_pos _).trans_le hρ
  have hu := (Real.le_log_iff_exp_le hρ0).mpr hρ
  have hD := denom_pos hu
  have hT : 0 < T := lt_of_lt_of_le (by positivity) h
  obtain ⟨R,D,hR,hD',hr⟩ := log_ratio hρ0 hT (by linarith) ((div_le_iff₀ hD).mp h)
  obtain ⟨C,hC,hb⟩ := Tag.moment ((Real.one_le_exp (by norm_num)).trans hρ) hT hD'
    (by positivity) hr
  exact ⟨R,C,hR,hC,hb⟩

end BoseGas2D.Gas

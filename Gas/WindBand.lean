module

public import Gas.Band

/-! # Macroscopic stiffness controls all winding probabilities and fills a central disk -/

public section

open MeasureTheory
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Disk
open BoseGas2D.Gas.Fourier

lemma central {a B q P Q : ℝ} (ha : 0 < a) (hB : 0 < B)
    (h0 : Real.exp (-4) / B ≤ area * P)
    (h : area * P - area * Q ≤ q / (a*B) * (Real.pi/(a*B/2)))
    (hw : q ≤ (a^2 * Real.exp (-4)/(4*Real.pi)) * B) :
    (Real.exp (-4)/(2*area))/B ≤ Q := by
  have hu : q / (a*B) * (Real.pi/(a*B/2)) ≤ Real.exp (-4)/(2*B) := by
    refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hw
      (by positivity : 0 ≤ a*B)) (by positivity : 0 ≤ Real.pi/(a*B/2))) ?_
    exact le_of_eq (by field_simp; norm_num)
  apply (mul_le_mul_iff_right₀ area_pos).mp
  rw [show area * (Real.exp (-4)/(2*area)/B) = Real.exp (-4)/(2*B) by
    have := area_pos; field_simp]
  linarith [show Real.exp (-4)/B = 2*(Real.exp (-4)/(2*B)) by ring]

theorem winding_points (Θ : ℝ) :
    ∃ ρ₀ c C δ : ℝ, 1 ≤ ρ₀ ∧ 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ : ℝ, 0 < L₀ ∧
        ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L ^ 2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 2 →
        ∀ w : Fin 2 → ℤ, windProb ρ L T (n+1) w ≤
          C * (T/ρ) * Real.exp (-(((w 0 : ℝ)^2 + (w 1 : ℝ)^2)/(8 * (ρ/T)))) ∧
          ((w 0 : ℝ)^2 + (w 1 : ℝ)^2 ≤ δ * (ρ/T) → c * (T/ρ) ≤ windProb ρ L T (n+1) w) := by
  obtain ⟨ρ₀,a,hρ₀,ha,H⟩ := rigid Θ
  have hΩ := area_pos
  refine ⟨max ρ₀ Θ,Real.exp (-4)/(2*area),Real.pi/(a*area),a^2*Real.exp (-4)/(4*Real.pi),
    le_max_of_le_left hρ₀,by positivity,by positivity,by positivity,fun ρ hρs T ht => ?_⟩
  obtain ⟨hρ',hθ⟩ := max_le_iff.mp hρs
  have hρ := hρ₀.trans hρ'
  have hρp := one_pos.trans_le hρ
  have hT := ht.1
  obtain ⟨L₀,hL₀,H'⟩ := H ρ hρ' T ht
  refine ⟨L₀,hL₀,fun n L hL hge hle w => ?_⟩
  have hL0 := hL₀.trans_le hL
  have hn : ((n+1:ℕ) : ℝ) ≤ 2*ρ*L^2 := by simpa using hle
  have hhi := phi_upper hρ hL0 hT (H' n L hL hge hle)
  have hb : 1 ≤ ρ/T := (one_le_div hT).mpr (ht.2.trans hθ)
  obtain ⟨hl,hu⟩ := zero_bounds hρ hL0 hT (n+1) hb (by positivity : 0 < a*(ρ/T))
    (phi_lower hρ hL0 hT hn) hhi
  constructor
  · have hk : windProb ρ L T (n+1) 0 ≤ Real.pi/(a*area)*(T/ρ) := by
      apply (mul_le_mul_iff_right₀ hΩ).mp
      exact hu.trans_eq (by field_simp)
    refine (winding_gaussian hρ hL0 hT (Nat.succ_pos n) w).2.trans ?_
    rw [mul_comm _ (windProb _ _ _ _ _)]
    refine mul_le_mul hk (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity)
    exact tail_sq hρp hL0 hT (Nat.succ_pos n) hn w
  intro hw
  rw [show T/ρ = (ρ/T)⁻¹ by rw [inv_div],← div_eq_mul_inv]
  exact central ha (by positivity) hl (difference_upper hρ hL0 hT (n+1)
    (by positivity : 0 < a*(ρ/T)) hhi w) hw

end BoseGas2D.Gas.Disk

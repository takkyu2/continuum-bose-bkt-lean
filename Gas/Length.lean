module

public import Gas.Radial
import BoseGas2D.Gas.LowTemperature

/-! # Divergence of the largest occupation and second-moment correlation length -/

public section
noncomputable section
open MeasureTheory

namespace BoseGas2D.Gas.Disk

variable {ρ L T R b A B : ℝ} {n : ℕ}

theorem from_moments (hR : 0 < R) (hb : 0 < b) (hA : 0 < A)
    (hB : b*ρ*R^4 ≤ B) (hAB : A ≤ 2*ρ*(areaCost*R^2) + B/R^2) :
    √(1/(4*(1+2*areaCost/b))) * R ≤ √(B/(4*A)) := by
  have hk := areaCost_pos
  have hr : A*R^2 ≤ 2*ρ*areaCost*R^4 + B := by
    have h := mul_le_mul_of_nonneg_right hAB (sq_nonneg R)
    rw [add_mul, div_mul_cancel₀ _ (by positivity)] at h
    linarith
  have h : A*R^2 ≤ (1+2*areaCost/b)*B := by
    have h := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2*areaCost/b)
    rw [show 2*areaCost/b*(b*ρ*R^4) = 2*ρ*areaCost*R^4 by field_simp] at h
    linarith
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_div_iff₀
    (by positivity) (by positivity)]
  linarith

theorem correlation_length_lower (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (hb : 0 < b)
    (hn : (n+1:ℝ) ≤ 2*ρ*L^2) (η : ℝ) (hA : 0 < spatialMoment ρ L T n 0)
    (hB : b*ρ*L^(4-η) ≤ spatialMoment ρ L T n 2) :
    √(1/(4*(1+2*areaCost/b))) * L^(1-η/4) ≤ correlationLength ρ L T n := by
  have hρ' := zero_lt_one.trans_le hρ
  let R := L^(1-η/4)
  have hR : 0 < R := by unfold R; positivity
  refine from_moments (ρ := ρ) hR hb hA ?_ ?_
  · have he : R^4 = L^(4-η) := by
      unfold R
      rw [← Real.rpow_mul_natCast hL.le, show (1-η/4)*(↑(4:ℕ):ℝ) = 4-η by push_cast; ring]
    rwa [he]
  · rw [moment_zero]
    exact localize hL hR (by positivity) (int_row hρ hL hT n 0) (row_nonneg hρ hL hT n 0)
      fun y => (density_bounds hρ hL hT n 0 y).2.2.trans ((div_le_iff₀ (by positivity)).mpr hn)

theorem low_moments (Θ : ℝ) :
    ∃ ρ₀ a b c W : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < W ∧ W ≤ ρ₀ ∧
      ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
        ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
          ρ * L ^ 2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 2 →
            a * ρ * L^(2-W/ρ) ≤ spatialMoment ρ L T n 0 ∧
            b * ρ * L^(4-W/ρ) ≤ spatialMoment ρ L T n 2 ∧
            c * L^(1-(W/ρ)/4) ≤ correlationLength ρ L T n := by
  obtain ⟨ρ₀,d,_,W,_,_,hρ₀,hd,_,hW,_,_,h⟩ := inverse_finite Θ
  have hk := areaCost_pos
  let b := d/(12*areaCost)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨max ρ₀ W,d/3,b,√(1/(4*(1+2*areaCost/b))),W,le_max_of_le_left hρ₀,by positivity,
    hb,by positivity,hW,le_max_right _ _,fun ρ hρs T ht => ?_⟩
  obtain ⟨hρ₁,hρ₂⟩ := max_le_iff.mp hρs
  have hρ := hρ₀.trans hρ₁
  have hρ' := zero_lt_one.trans_le hρ
  obtain ⟨L₀,_,H⟩ := h ρ hρ₁ T ht
  refine ⟨max 1 L₀,le_max_left _ _,fun n L hLs hge hle => ?_⟩
  obtain ⟨hL,hL'⟩ := max_le_iff.mp hLs
  have hL0 := zero_lt_one.trans_le hL
  have hr := (H n L hL' hge hle).2.2
  have hm := moment_power (n := n) hρ hL ht.1 hd (show 0 ≤ W/ρ by positivity)
    ((div_le_one hρ').mpr hρ₂) fun y => by simpa only [row,zero_add] using (hr 0 y).2.1
  exact ⟨hm.1, hm.2, correlation_length_lower hρ hL0 ht.1 hb hle _ (lt_of_lt_of_le (by positivity) hm.1) hm.2⟩

end BoseGas2D.Gas.Disk

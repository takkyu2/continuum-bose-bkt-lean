module

public import Gas.DiskAreaCost

/-! # Lower bounds on zeroth and second moments from a uniform floor -/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoseGas2D.Gas.Disk
open LoopBounds

variable {ρ L T A d η : ℝ} {n : ℕ}

theorem const_integral (hL : 0 < L) (A : ℝ) :
    (∫ _y in cell L, A) = L^2 * A := by
  rw [setIntegral_const, Measure.real, volume_cell hL, ENNReal.toReal_ofReal (sq_nonneg _),
    smul_eq_mul]

theorem distance_lower (hL : 0 < L) :
    L^4 / (4*areaCost) ≤ ∫ y in cell L, torusNorm L y ^ 2 := by
  have ha := areaCost_pos
  let R := Real.sqrt (L^2 / (2*areaCost))
  have hR : 0 < R := by unfold R; positivity
  have hi : IntegrableOn (fun _ : Plane => (1:ℝ)) (cell L) :=
    integrableOn_const (by rw [volume_cell hL]; exact ENNReal.ofReal_ne_top)
  have h := localize hL hR zero_le_one hi (fun _ => zero_le_one) (fun _ => le_rfl)
  have he : R^2 = L^2 / (2*areaCost) := Real.sq_sqrt (by positivity)
  simp only [const_integral hL, mul_one, one_mul, he] at h
  have hu := (le_div_iff₀ (by positivity : 0 < L^2/(2*areaCost))).mp
    (sub_le_iff_le_add'.mpr h)
  refine le_trans (le_of_eq ?_) hu
  field_simp
  ring

theorem moment_floor (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (hA : 0 ≤ A)
    (h : ∀ y ∈ cell L, A ≤ row ρ L T n 0 y) :
    L^2 * A ≤ spatialMoment ρ L T n 0 ∧
    L^4 / (4*areaCost) * A ≤ spatialMoment ρ L T n 2 := by
  have hi : IntegrableOn (fun _ : Plane => A) (cell L) :=
    integrableOn_const (by rw [volume_cell hL]; exact ENNReal.ofReal_ne_top)
  have hr := int_row hρ hL hT n 0
  constructor
  · rw [← const_integral hL, moment_zero]
    exact setIntegral_mono_on hi hr (measurableSet_cell L) h
  · refine (mul_le_mul_of_nonneg_right (distance_lower hL) hA).trans ?_
    rw [← integral_mul_const]
    exact setIntegral_mono_on (integrable_radial hL hi 2) (integrable_radial hL hr 2)
      (measurableSet_cell L) fun y hy => mul_le_mul_of_nonneg_left (h y hy) (sq_nonneg _)

theorem radial_floor (hL : 1 ≤ L) (hη : 0 ≤ η) (hη' : η ≤ 1) {y : Plane} (hy : y ∈ cell L) :
    (3:ℝ)⁻¹ * L^(-η) ≤ (1 + torusNorm L y)^(-η) := by
  have hL' := zero_lt_one.trans_le hL
  have h₁ : (3:ℝ)⁻¹ ≤ (3:ℝ)^(-η) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc _ ≤ (3:ℝ)^(-η) * L^(-η) := mul_le_mul_of_nonneg_right h₁ (by positivity)
       _ = (3*L)^(-η) := (Real.mul_rpow (by norm_num) hL'.le).symm
       _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by linarith [Unfold.torusNorm_nonneg L y])
         (by linarith [cell_distance hL' hy]) (by linarith)

theorem moment_power (hρ : 1 ≤ ρ) (hL : 1 ≤ L) (hT : 0 < T) (hd : 0 < d)
    (hη : 0 ≤ η) (hη' : η ≤ 1)
    (h : ∀ y, d * ρ * (1 + torusNorm L y)^(-η) ≤ row ρ L T n 0 y) :
    d/3 * ρ * L^(2-η) ≤ spatialMoment ρ L T n 0 ∧
    d/(12*areaCost) * ρ * L^(4-η) ≤ spatialMoment ρ L T n 2 := by
  have hL' := zero_lt_one.trans_le hL
  have hρ' := zero_lt_one.trans_le hρ
  have ha := areaCost_pos
  have hu := moment_floor (n := n) hρ hL' hT
    (by positivity : 0 ≤ d*ρ*((3:ℝ)⁻¹*L^(-η))) fun y hy =>
    (mul_le_mul_of_nonneg_left (radial_floor hL hη hη' hy) (by positivity)).trans (h y)
  refine ⟨le_trans (le_of_eq ?_) hu.1, le_trans (le_of_eq ?_) hu.2⟩
  · rw [sub_eq_add_neg, Real.rpow_add hL', Real.rpow_two]; ring
  · rw [sub_eq_add_neg, Real.rpow_add hL',
      show L^(4:ℝ) = L^(4:ℕ) by norm_cast]
    field_simp
    ring

end BoseGas2D.Gas.Disk

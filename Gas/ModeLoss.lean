module

public import Gas.Bell
public import Gas.WindPoint

/-! # The mass of a mode and the loss from shifting its Fourier frequency -/

public section

open MeasureTheory Set Real

namespace BoseGas2D.Gas.Fourier
open Disk

variable {A B ρ L T : ℝ} {n : ℕ}

lemma loss (hA : 0 < A) (w : Fin 2 → ℤ) (z : ℝ × ℝ) :
    bell A z * (1-Real.cos (mode w z)) ≤ radiusSq w / A * bell (A/2) z := by
  have hw : 0 ≤ radiusSq w := by unfold radiusSq; positivity
  have he : (mode w z)^2 ≤ radiusSq w * size z := by
    unfold mode radiusSq size
    nlinarith [sq_nonneg (z.1 * (w 1 : ℝ) - z.2 * (w 0 : ℝ))]
  have hc : 1-Real.cos (mode w z) ≤ radiusSq w * size z / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := mode w z)]
  refine (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans ?_
  have hb : bell (A/2) z = bell A z * Real.exp (A*size z/2) := by
    rw [bell,bell,← Real.exp_add]; congr 1; ring
  rw [hb]
  calc _ = radiusSq w / A * (bell A z * (A*size z/2)) := by simp only [bell]; field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (A*size z/2)]) (Real.exp_pos _).le) (by positivity)

lemma difference_upper (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (hA : 0 < A)
    (hh : phi ρ L T n ≤ᵐ[square] bell A) (w : Fin 2 → ℤ) :
    area * windProb ρ L T n 0 - area * windProb ρ L T n w ≤
      radiusSq w / A * (π/(A/2)) := by
  obtain ⟨h0,e0⟩ := integrable_phi hρ hL hT n
  obtain ⟨hw,ew⟩ := integrable_prob hρ hL hT n w
  rw [← e0,← ew,← integral_sub h0 hw]
  have hm := (int_bell (half_pos hA)).const_mul (radiusSq w / A)
  have hi : (fun z => phi ρ L T n z - phi ρ L T n z * Real.cos (mode w z)) ≤ᵐ[square]
      fun z => radiusSq w / A * bell (A/2) z := by
    filter_upwards [hh] with z hz
    rw [← mul_one_sub]
    exact (mul_le_mul_of_nonneg_right hz
      (sub_nonneg.mpr (Real.cos_le_one _))).trans (loss hA w z)
  refine (integral_mono_ae (h0.sub hw) hm hi).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (upper (half_pos hA)) (by unfold radiusSq; positivity)

lemma zero_bounds (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (hB : 1 ≤ B) (hA : 0 < A)
    (hl : bell (2*B) ≤ᵐ[square] phi ρ L T n) (hh : phi ρ L T n ≤ᵐ[square] bell A) :
    Real.exp (-4) / B ≤ area * windProb ρ L T n 0 ∧ area * windProb ρ L T n 0 ≤ π/A := by
  obtain ⟨hi,he⟩ := integrable_phi hρ hL hT n
  rw [← he]
  exact ⟨(lower hB).trans (integral_mono_ae (int_bell (by positivity)) hi hl),
    (integral_mono_ae hi (int_bell hA) hh).trans (upper hA)⟩

end BoseGas2D.Gas.Fourier

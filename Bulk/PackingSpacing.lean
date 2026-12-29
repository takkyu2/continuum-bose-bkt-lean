module

public import Bulk.PackingBridge

/-! # Preparing a fixed positive separation fraction at high density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

variable {κ R ε Y : ℝ}

lemma spacing (hκ : 0 < κ) (hR : 0 < R) (hε : 0 < ε) (hY : 0 < Y) :
    ∃ b : ℝ, 0 < b ∧ ∀ ρ : ℝ, 0 < ρ → 1/ρ < b →
      ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧ ζ ≤ ε ∧ ρ*ζ^3=κ ∧ R/ρ ≤ ζ/4 ∧ Y ≤ ρ*ζ^2 := by
  let a := min (min 1 ε) (min (κ/(4*R)) (κ/Y))
  have ha : 0 < a := by unfold a;positivity
  refine ⟨a^3/κ,by positivity,fun ρ hρ h => ?_⟩
  let ζ := (κ/ρ) ^ ((3:ℕ):ℝ)⁻¹
  have hz : 0 < ζ := by unfold ζ;positivity
  have he : ζ^3 = κ/ρ := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have he' : ρ*ζ^3=κ := by rw [he];field_simp
  have hz' : ζ ≤ a := by
    by_contra! ht
    have hp := pow_lt_pow_left₀ ht ha.le (by decide : (3:ℕ) ≠ 0)
    rw [div_lt_div_iff₀ hρ hκ] at h
    linarith [mul_lt_mul_of_pos_left hp hρ]
  simp only [a,le_min_iff] at hz'
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := hz'
  refine ⟨ζ,hz,h1,h2,he',?_,?_⟩
  · rw [le_div_iff₀ (by positivity),← he'] at h3
    have hs := pow_le_of_le_one hz.le h1 (by decide : (2:ℕ) ≠ 0)
    rw [div_le_div_iff₀ hρ (by norm_num : (0:ℝ)<4)]
    exact le_of_mul_le_mul_left (by linarith only [h3,mul_le_mul_of_nonneg_left hs (mul_nonneg hρ.le hz.le)]) hz
  · rw [le_div_iff₀ hY,← he'] at h4
    exact le_of_mul_le_mul_left (by linarith) hz

end Bulk.Packing

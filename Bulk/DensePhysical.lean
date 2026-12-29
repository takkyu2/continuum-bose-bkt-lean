module

public import Bulk.DenseShape

/-! # Admissibility at every sufficiently small density, with the cutoff removed last -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

variable {R b r : ℝ}

lemma Portion.test (h : Portion v R ω) (hb : 0 < b)
    (hr : b * R ≤ 1) (hc : b * R^3 ≤ (strength v)^2)
    (hm : 1 ≤ m) (hm' : ((b*R)^2)⁻¹ ≤ m) :
    KernelTest (Normal.scaled v b) (1 / (b * strength v)) ω m := by
  have hi := h.pos
  have hw := h.fraction
  have hR := h.radius
  refine ⟨hm,Normal.scaled_legal h.rep hb,fun z hz => h.scaled_range hb z (hr.trans_lt hz),
    ?_,_,_,_,by positivity,hm',by positivity,?_,?_,h.seed hb,fun x => ?_⟩
  · rw [Normal.mass h.rep hb,div_div_eq_mul_div,div_one]
    linarith [mul_pos hb hi]
  · rw [inv_mul_cancel₀ (by positivity)]
  · field_simp
    exact hc
  · rw [ENNReal.ofReal_mul hw.le]
    exact (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr h.small)).trans
      ENNReal.ofReal_toReal_le

theorem Portion.densities (h : Portion v R ω) (D : ℝ) (hD : 0 < D) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      let b := √(strength v * r)
      let ρ := r / b^3
      D ≤ ρ ∧ 0 < b ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, KernelTest (Normal.scaled v b) ρ ω m := by
  have hi := h.pos
  have hR := h.radius
  let I := strength v
  have hI : 0 < I := hi
  let C := min (1 / R) (min (I^2/R^3) (1/(D*I)))
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C^2/I,by positivity,fun r hr hs => ?_⟩
  let b := √(I * r)
  have hb : 0 < b := by unfold b; positivity
  have he : b^2 = I*r := Real.sq_sqrt (by positivity)
  have h₁ : b ≤ C := Real.sqrt_le_iff.mpr ⟨hC.le,by
    rw [mul_comm];exact (le_div_iff₀ hI).mp hs⟩
  obtain ⟨ha,hc,hd⟩ := (show b ≤ 1/R ∧ b ≤ I^2/R^3 ∧ b ≤ 1/(D*I) by
    simpa [C,le_min_iff] using h₁)
  have hd' : D ≤ 1/(b*I) := (le_div_iff₀ (by positivity)).mpr (by
    linarith only [(le_div_iff₀ (by positivity)).mp hd])
  have hρ : r/b^3 = 1/(b*I) := by rw [pow_succ,he];field_simp
  change D ≤ r/b^3 ∧ 0 < b ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, KernelTest (Normal.scaled v b) (r/b^3) ω m
  rw [hρ]
  refine ⟨hd',hb,max 1 ⌈((b*R)^2)⁻¹⌉₊,fun m hm =>
    h.test hb ((le_div_iff₀ hR).mp ha) ((le_div_iff₀ (by positivity)).mp hc) (max_le_iff.mp hm).1 ?_⟩
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (max_le_iff.mp hm).2)

end Bulk.Dense

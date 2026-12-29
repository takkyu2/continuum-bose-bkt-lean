module

public import Bulk.DuneSpan

/-! # Uniform bounds on the radius in healing-length units -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dune
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Half Lagoon Inlet Rivulet Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {o : Space} {L T s t h a b c d ε R x y z : ℝ}
    {C D A H B δ θ α u d₀ : ℝ} {n j k m i q N : ℕ} {U V K M : ℝ≥0∞}

variable {Λ : ℝ}

def width (Λ : ℝ) := 64*√(2*Λ)

lemma width_pos (h : 1 ≤ Λ) : 0 < width Λ := by
  have := zero_lt_one.trans_le h
  unfold width;positivity

variable (w : Size d T Λ s q)
include w

lemma Size.temp : 0 < T := w.density.trans_le w.above

lemma Size.pos : 0 < s := by
  have := w.temp
  have := w.legs
  rw [w.time];positivity

lemma Size.radius_pos : 0 < Brook.radius s := by
  have := w.pos
  unfold Brook.radius;positivity

lemma Size.scales : 1 ≤ √s * √d ∧ √Λ ≤ Brook.radius s * √d ∧
    Brook.radius s * √d ≤ width Λ := by
  have hh := Real.sqrt_le_sqrt w.low
  have hl := Real.one_le_sqrt.mpr w.one
  rw [Real.sqrt_mul w.pos.le] at hh
  refine ⟨hl.trans hh,?_,?_⟩
  · unfold Brook.radius;linarith
  rw [width,Brook.radius,mul_assoc,← Real.sqrt_mul w.pos.le]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt w.high) (by norm_num)

lemma Size.large (h : Span δ H ε Λ) : H ≤ Brook.radius s * √d := h.size.trans w.scales.2.1

lemma Size.wide (h : Span δ H ε Λ) : Wide (Brook.radius s) (1/T) ε := by
  have ht := one_div_pos.mpr w.temp
  have hq : Λ ≤ q := by
    refine w.low.trans ?_
    rw [w.time,mul_assoc]
    exact mul_le_of_le_one_right (by positivity)
      (by rw [one_div,inv_mul_le_iff₀ w.temp,mul_one];exact w.above)
  rw [Wide,Brook.radius,mul_pow,Real.sq_sqrt w.pos.le,w.time]
  refine ⟨?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right (w.one.trans hq) ht.le]
  rw [show 64^2*(q*(1/T))/(16*(1/T)) = 256*q by have := w.temp;field_simp <;> ring]
  have hx := (h.far.trans (mul_le_mul_of_nonneg_left hq (mul_pos h.loss unit_pos).le))
  linarith

end Bulk.Dune

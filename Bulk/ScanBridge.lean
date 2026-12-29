module

public import Bulk.ScanBall
public import Bulk.ScanDecay

/-! # An averaged local test on a short segment suffices -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}

open VisitBound Metric

variable {k : ℕ} [NeZero k] {M : ℕ} {P u σ σ' δ g : ℝ} {x x' : Space}
  {U : Finset (Fin 3 → ZMod k)} {F : Space → Space → ℝ≥0∞}

def budget (u P g : ℝ) := Spread.vol 1 * Real.exp (-2*(g/16)) / bufferCost u P

lemma budget_pos (hu : 0 < u) (P g : ℝ) : 0 < budget u P g :=
  div_pos (mul_pos (Spread.vol_pos one_pos) (Real.exp_pos _)) (buffer_pos hu P)

structure Light (L δ u P g : ℝ) (U : Finset (Fin 3 → ZMod k)) (F : Space → Space → ℝ≥0∞) : Prop where
  meas : Measurable (Function.uncurry F)
  support : ∀ a z, F a z ≠ 0 → boxOf L k a ∈ U ∧ ‖z-a‖ ≤ L/k
  small : ∀ b : Space, ∫⁻ a in ball b 1, ∫⁻ z, kernel δ (z-a) * F a z ≤
    ENNReal.ofReal (budget u P g)

lemma cancel (hu : 0 < u) {Y B : ℝ} (hy : 0 ≤ Y) :
    ENNReal.ofReal (bufferCost u P * Real.exp (-2*B) * Y) * ENNReal.ofReal (budget u P g) =
      ENNReal.ofReal (Spread.vol 1) * ENNReal.ofReal (Real.exp (-2*(g/16+B)) * Y) := by
  have hp := buffer_pos hu P
  have hv := Spread.vol_pos one_pos
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hv.le]
  congr 1
  unfold budget
  rw [mul_add, Real.exp_add]
  field_simp

lemma Light.bridge (hf : Light L ((r:ℝ)*h) u P g U F) (hL : 0 < L)
    (hh : 0 < h) (hr : 0 < r) (hs : 1 ≤ L/k) (hs' : (L/k)^2 ≤ P)
    (hM : ∀ l, boxOf L k x ∈ boxNear l U → boxOf L k x' ∈ boxNear l U → M ≤ l)
    (hu : 0 < u) (ht : 1/u ≤ σ) (ht' : σ ≤ 1) (ht₁ : 1/u ≤ σ') (ht₂ : σ' ≤ 1)
    (hd : 3*σ ≤ 2*(σ+r*h+σ')) (hd' : 3*σ' ≤ 2*(σ+r*h+σ')) (hd₀ : (r:ℝ)*h ≤ 1) :
    bridgeIntegral h σ σ' r (fun w => F (w 0) (w (Fin.last r))) x x' ≤
      ENNReal.ofReal (Real.exp (-2*(g/16+1/512*(M:ℝ)^2)) * heat (2*(σ+r*h+σ')) (x'-x)) := by
  let D := σ+r*h+σ'
  have ht₀ := (one_div_pos.mpr hu).trans_le ht
  have ht₃ := (one_div_pos.mpr hu).trans_le ht₁
  have hD : 1/u ≤ D := by unfold D;linarith [show 0 ≤ (r:ℝ)*h by positivity]
  have hD' : D ≤ 3 := by unfold D;linarith
  have hd₁ := lt_of_lt_of_le (one_div_pos.mpr hu) hD
  have hC := Unfold.heat_nonneg (show 0 < 2*D by positivity) (x'-x)
  rw [collapse hh hr hf.meas]
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr
    (Spread.vol_pos one_pos)).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [← cancel (g:=g) (P:=P) (B:=(1:ℝ)/512*M^2) hu hC]
  have hm : Measurable (fun p : Space × Space => F p.1 p.2) := hf.meas
  have h₁ : Measurable fun p : Space × Space => kernel (r*h) (p.2-p.1) := by fun_prop
  have h₂ : Measurable fun p : Space × Space => kernel σ (p.1-x) * kernel σ' (x'-p.2) := by fun_prop
  refine sweep x (h₂.mul (h₁.mul hm)).lintegral_prod_right' (h₁.mul hm).lintegral_prod_right' ?_ hf.small
  intro a b hb
  have hm' : Measurable (F a) := hf.meas.comp (measurable_prodMk_left (x:=a))
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun z => ?_
  by_cases hz : F a z = 0
  · simp [hz]
  refine mul_le_mul_left ?_ _
  obtain ⟨ha,haz⟩ := hf.support a z hz
  have e := kernels haz hs' hb.le (shell hL hs ha haz hM) hu hD hD' ht ht' ht₁ ht₂ hd hd'
  unfold kernel
  rw [← ENNReal.ofReal_mul (Unfold.heat_nonneg ht₀ _), ← ENNReal.ofReal_mul
    (mul_nonneg (mul_nonneg (buffer_pos hu P).le (Real.exp_pos _).le) hC)]
  exact ENNReal.ofReal_le_ofReal e

end Bulk.Scan

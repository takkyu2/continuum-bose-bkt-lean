module

public import Bulk.WindBand

/-! # A central ball with two-sided winding bounds -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Winding

open MeasureTheory Real Bulk.Cube
open scoped ENNReal

def peakBound (a : ℝ) := (√(π/a))^3

lemma peakBound_pos {a : ℝ} (ha : 0 < a) : 0 < peakBound a := by
  unfold peakBound
  positivity

lemma divide {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    (√(π/(a*B)))^3 = peakBound a / (√B)^3 := by
  rw [show π/(a*B) = (π/a)/B by ring,Real.sqrt_div (by positivity),div_pow]
  rfl

def width (a : ℝ) := a * Real.exp (-6) / (2 * peakBound (a/2))

lemma width_pos {a : ℝ} (ha : 0 < a) : 0 < width a := by
  have h := peakBound_pos (half_pos ha)
  unfold width
  positivity

lemma central {a B q P Q : ℝ} (ha : 0 < a) (hB : 0 < B)
    (h0 : Real.exp (-6) / (√B)^3 ≤ area * P)
    (h : area * P - area * Q ≤ q / (a*B) * (√(π/(a*B/2)))^3)
    (hw : q ≤ width a * B) :
    (Real.exp (-6)/(2*area))/(√B)^3 ≤ Q := by
  have hf := peakBound_pos (half_pos ha)
  rw [show a*B/2 = a/2*B by ring,divide (half_pos ha) hB] at h
  have hu : q / (a*B) * (peakBound (a/2) / (√B)^3) ≤ Real.exp (-6)/(2*(√B)^3) := by
    refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hw
      (by positivity : 0 ≤ a*B)) (by positivity : 0 ≤ peakBound (a/2) / (√B)^3)) ?_
    unfold width
    exact le_of_eq (by field_simp)
  apply (mul_le_mul_iff_right₀ area_pos).mp
  rw [show area * (Real.exp (-6)/(2*area)/(√B)^3) = Real.exp (-6)/(2*(√B)^3) by
    have := area_pos; field_simp]
  linarith [show Real.exp (-6)/(√B)^3 = 2*(Real.exp (-6)/(2*(√B)^3)) by ring]

theorem points {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {ρ L T a : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T) (ha : 0 < a) {n : ℕ}
    (hn : ((n+1:ℕ) : ℝ) ≤ 2*ρ*L^3) (hb : 1 ≤ ρ*L/T)
    (ht : twistBounds v ρ L T n a) (w : Fin 3 → ℤ) :
    windProb v L T (n+1) w ≤ (peakBound a / area) / (√(ρ*L/T))^3 *
        Real.exp (-(radiusSq w/(8*(ρ*L/T)))) ∧
      (radiusSq w ≤ width a * (ρ*L/T) →
        (Real.exp (-6)/(2*area))/(√(ρ*L/T))^3 ≤ windProb v L T (n+1) w) := by
  have hΩ := area_pos
  have hp := peakBound_pos ha
  have hhi := phi_upper hv hL hT (fun z => (ht z).2)
  have hB := one_pos.trans_le hb
  obtain ⟨hl,hu⟩ := zero_bounds hv hL hT (n+1) hb (mul_pos ha hB)
    (phi_lower hv hL hT hn) hhi
  constructor
  · have hk : windProb v L T (n+1) 0 ≤ (peakBound a / area) / (√(ρ*L/T))^3 := by
      apply (mul_le_mul_iff_right₀ hΩ).mp
      rw [divide ha hB] at hu
      exact hu.trans_eq (by field_simp)
    refine (winding_gaussian hv hL hT (Nat.succ_pos n) w).2.trans ?_
    rw [mul_comm _ (windProb _ _ _ _ _)]
    refine mul_le_mul hk (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity)
    exact tail_sq hρ hL hT (Nat.succ_pos n) hn w
  exact central ha hB hl (difference_upper hv hL hT (n+1)
    (mul_pos ha hB) hhi w)

end Bulk.Winding

module

public import Bulk.LapPrice

/-! # Budgeting the cost in central and off-center winding sectors -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lap

open MeasureTheory Filter Topology Set Limit Tag
open BoseGas2D.Gas (pairSum part orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T ρ D A : ℝ} {n : ℕ}

lemma polynomial {z c : ℝ} (hz : 0 < z) (hc : 0 < c) (k : ℕ) :
    ∃ L₀ : ℝ, ∀ L : ℝ, 1 ≤ L → L₀ ≤ L → z * L^k ≤ c * Real.exp L := by
  let m : ℝ := (k+1).factorial
  refine ⟨z*m/c,fun L hL hl => ?_⟩
  have h := Real.pow_div_factorial_le_exp L (zero_le_one.trans hL) (k+1)
  have hm : 0 < m := by unfold m;positivity
  have hh : z*m ≤ c*L := (div_le_iff₀' hc).mp hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hc.le)
  rw [← mul_div_assoc,le_div_iff₀ hm,pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_right hh
    (pow_nonneg (zero_le_one.trans hL) k)]

lemma simple {z H : ℝ} (hz : 0 < z) :
    ∃ L₀ : ℝ, ∀ L : ℝ, 1 ≤ L → L₀ ≤ L →
      L^3 * (z * Real.exp (-((H+1)*L))) ≤ Real.exp (-(H*L)) := by
  obtain ⟨L₀,h⟩ := polynomial hz one_pos 3
  refine ⟨L₀,fun L hl h₀ => ?_⟩
  rw [← mul_assoc,mul_comm (L^3)]
  refine (mul_le_mul_of_nonneg_right (h L hl h₀) (Real.exp_pos _).le).trans_eq ?_
  rw [one_mul,← Real.exp_add]
  ring_nf

lemma relative {d T a H z c C : ℝ} (hd : 0 < d) (hT : 0 < T) (ha : 0 < a) (hH : 0 < H)
    (hz : 0 < z) (hc : 0 < c) (hC : 0 < C) :
    ∃ D K : ℝ, 0 < D ∧ ∀ L : ℝ, 1 ≤ L → K ≤ L →
      L^3 * (z * Real.exp (-(D*L))) ≤ Real.exp (-(H*L)) *
        (c * Real.exp (-(C*(a*(d*L/T))^2/(d*L/T))) / (Real.sqrt (d*L/T))^3) := by
  let x := d/T
  have hx : 0 < x := div_pos hd hT
  obtain ⟨K,h⟩ := polynomial (show 0 < z*x^3 by positivity) hc 6
  refine ⟨1+H+C*a^2*x,max K (1/x),by positivity,fun L hl hk => ?_⟩
  have hL := one_pos.trans_le hl
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hk
  have hr := (div_le_iff₀' hx).mp hk₂
  have he : d*L/T = x*L := by unfold x;ring
  have hs : Real.sqrt (x*L) ≤ x*L := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
  rw [he,← mul_div_assoc (Real.exp (-(H*L))),le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 3)
    (by positivity : 0 ≤ L^3 * (z * Real.exp (-((1+H+C*a^2*x)*L))))).trans ?_
  rw [show L^3 * (z * Real.exp (-((1+H+C*a^2*x)*L))) * (x*L)^3 =
        z*x^3*L^6 * Real.exp (-((1+H+C*a^2*x)*L)) by ring]
  refine (mul_le_mul_of_nonneg_right (h L hl hk₁) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,mul_left_comm (Real.exp (-(H*L))),← Real.exp_add]
  congr 2
  field_simp
  ring

end Bulk.Lap

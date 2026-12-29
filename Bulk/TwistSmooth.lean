module

public import Bulk.TwistFree
public import Gas.WindSecond
public import BoseGas2D.Gas.GasLimitDeriv

/-! # Twice differentiating the vector response in finite volume -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

open Bulk.Cut
open BoseGas2D.Gas.Limit (hasDerivAt_cosSeries hasDerivAt_sinSeries iteratedDeriv_two_log)

theorem moment_sum (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space) :
    Summable fun g : Move n => wt v L (1/T) g * (1 + projected z g.shift ^ 2) := by
  have ht := one_div_pos.mpr hT
  have h := fun r => (total_moment hv hL ht n z r).1
  refine Summable.of_nonneg_of_le (fun g => mul_nonneg (wt_pos hv L ht g) (by positivity))
    (fun g => ?_) ((h 1).add (h (-1)))
  simp only [one_mul,neg_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Gas.Disk.exp_pair (projected z g.shift)])
    (wt_pos hv L ht g)

def response (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (z : Space) (θ : ℝ) :=
  -T * Real.log (twistedZ v L T n z θ).re

def moment (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (z : Space) :=
  (n.factorial:ℝ)⁻¹ * ∑' g : Move n, wt v L (1/T) g * projected z g.shift ^ 2

theorem smooth (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space) :
    let f := response v L T n z
    Differentiable ℝ f ∧ DifferentiableAt ℝ (deriv f) 0 ∧ deriv f 0 = 0 ∧
      iteratedDeriv 2 f 0 = T * (moment v L T n z / (partitionFunction v L T n 0).re) := by
  let G := fun θ => (twistedZ v L T n z θ).re
  let G' (θ : ℝ) := (n.factorial:ℝ)⁻¹ * ∑' g : Move n,
    -(wt v L (1/T) g * projected z g.shift * Real.sin (θ * projected z g.shift))
  have hp (θ) : 0 < G θ := (all_angles hv hL hT n z θ).1
  have hs := moment_sum hv hL hT n z
  have hw := wt_pos (n:=n) hv L (one_div_pos.mpr hT)
  have h₁ (θ) : HasDerivAt G (G' θ) θ := by
    change HasDerivAt (fun s => (twistedZ v L T n z s).re) _ _
    simp_rw [char_eq hv hL hT]
    exact (hasDerivAt_cosSeries hw hs θ).const_mul _
  have h₂ : HasDerivAt G' (-moment v L T n z) 0 := by
    simpa only [G',moment,zero_mul,Real.cos_zero,mul_one,tsum_neg,mul_neg] using
      (hasDerivAt_sinSeries hw hs 0).const_mul (n.factorial:ℝ)⁻¹
  have h₀ : G' 0 = 0 := by simp [G']
  have hf (s) : HasDerivAt (response v L T n z) (-T * (G' s / G s)) s :=
    ((h₁ s).log (hp s).ne').const_mul _
  have he : deriv (response v L T n z) = fun s => -T * (G' s / G s) :=
    funext fun s => (hf s).deriv
  refine ⟨fun s => (hf s).differentiableAt,?_,by rw [he];simp [h₀],?_⟩
  · rw [he]
    exact ((h₂.div (h₁ 0) (hp 0).ne').const_mul _).differentiableAt
  · have h := iteratedDeriv_two_log (T:=T) h₁ h₂ h₀ (hp 0)
    simp only [G,zero hv.measurable hL hT,neg_div,neg_mul_neg] at h
    exact h

end Bulk.Vector

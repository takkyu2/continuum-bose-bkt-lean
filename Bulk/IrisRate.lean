module

public import Bulk.GlowBudget
public import Bulk.IrisTotal

/-! # Allocating an exponential probability to every possible bad set -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Iris
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Glow
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D B : ℝ}


def rate (D δ : ℝ) := Real.exp (-(8*D/δ))

lemma one_case (hD : 0 < D) (hd : 0 < δ) (hμ : 0 < μ)
    (hn : μ*z/2 ≤ n) (hs : δ*n/D < μ*k)
    (hθ : 0 ≤ θ) (ht : θ ≤ rate D δ) :
    θ^k ≤ Real.exp (-(4*z)) := by
  refine (pow_le_pow_left₀ hθ ht k).trans ?_
  rw [rate,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [div_lt_iff₀ hD] at hs
  have h1 := mul_le_mul_of_nonneg_left hn hd.le
  rw [mul_neg,neg_le_neg_iff,← mul_div_assoc,le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ hμ
  linarith only [hs,h1]

lemma subset_total (k : ℕ) (hk : 0 < k) :
    2^k * (4 * Real.exp (-(4*(k:ℝ)))) ≤ 4/(k:ℝ) := by
  have h1 : (2:ℝ)^k ≤ Real.exp (k:ℝ) := by
    simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) k
  rw [le_div_iff₀ (by positivity),Real.exp_neg]
  have h2 : (k:ℝ) ≤ Real.exp (3*k) := by linarith [Real.add_one_le_exp (3*k)]
  have h3 := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add,show (k:ℝ)+3*k = 4*k by ring] at h3
  field_simp
  linarith

def Tail (v : Space → ℝ≥0∞) (L T ρ D : ℝ) (m n k J : ℕ) :=
  ∀ U : Finset (Cell k), U.Nonempty → ∀ a : ℝ, ρ*(L/k)^3*U.card ≤ a →
    gridMean v L T m (fun w : Legs n J =>
      if D*a ≤ (boxCount L k U (fun i => w i 0) : ℝ) then 1 else 0) ≤
        ENNReal.ofReal (4 * Real.exp (-a))

end Bulk.Iris

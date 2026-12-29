module

public import Bulk.PackingFamily

/-! # Heat-kernel costs at intermediate and macroscopic times -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

def loadFactor (v : Space → ℝ≥0∞) (B : ℝ) := boost B * K * strength v

lemma loadFactor_nn (v : Space → ℝ≥0∞) (B : ℝ) : 0 ≤ loadFactor v B :=
  mul_nonneg (mul_pos (boost_pos B) K_pos).le (strength_nn v)

variable {A τ : ℝ} {b c : ι → Space} {μ : ι → Measure (Trace j)} [∀ i, IsProbabilityMeasure (μ i)]

lemma Family.late (f : Family v L ζ A h B b c μ) (l : Fin j)
    (hr : 0 < r) (hr1 : r ≤ 1) (hl : r^2 ≤ span h l)
    (S : Finset ι) (m : ℕ) (x : Space) :
    ∑ k ∈ S, payment v L m x l (μ k) ≤ S.card * (loadFactor v B / r^3) := by
  have ht : r ≤ √(span h l) := Real.le_sqrt_of_sq_le hl
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := pay_sum f.gd.rep f.gd.side f.step hr l ht hr1 (le_refl (2*r))
    {k} b c μ (by simp) f.law m x
  rw [Finset.sum_singleton] at h
  exact h.trans_eq (by unfold loadFactor;ring)

def singular (τ t : ℝ) := 1/(√(t+τ))^3

lemma singular_nn (τ t : ℝ) : 0 ≤ singular τ t := by unfold singular;positivity

lemma inverse (hz : 0 < ζ) (ht : 0 < t) (hp : 0 < τ) (hl : τ ≤ t) :
    1/(min (ζ/2) (√t))^3 ≤ 8/ζ^3+8*singular τ t := by
  rcases le_total (ζ/2) (√t) with he|he
  · rw [min_eq_left he,show 1/(ζ/2)^3=8/ζ^3 by ring]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (singular_nn _ _))
  rw [min_eq_right he]
  have hv : √(t+τ) ≤ 2*√t := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt ht.le]⟩
  refine le_add_of_nonneg_of_le (by positivity) ?_
  unfold singular
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 3]

lemma Family.middle (f : Family v L ζ A h B b c μ) (l : Fin j)
    (hp : 0 < τ) (hl : τ ≤ span h l) (S : Finset ι) (m : ℕ) (x : Space) :
    ∑ k ∈ S, payment v L m x l (μ k) ≤
      loadFactor v B * (8/ζ^3+8*singular τ (span h l)) := by
  have hz := f.gd.sep
  have ht := span_pos f.step l
  let r := min (ζ/2) (√(span h l))
  have hr : 0 < r := by unfold r;positivity
  have hrζ : r ≤ ζ/2 := min_le_left _ _
  refine (pay_sum f.gd.rep f.gd.side f.step hr l (min_le_right _ _) (by linarith [f.gd.small])
    (show 2*r ≤ ζ by linarith) S b c μ (fun k _ d _ => f.tips l k d) f.law m x).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (inverse hz ht hp hl)
    (loadFactor_nn v B))
  unfold r loadFactor;ring

end Bulk.Packing

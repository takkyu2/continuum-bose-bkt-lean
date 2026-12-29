module

public import Bulk.ShiftSelectLoss

/-! # A returning lift can be chosen at no more than its mean cost -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Classical
open scoped ENNReal
open Bulk.Cut

variable {E G : Type} [MeasurableSpace E] [Group G] [Countable G]
  {act : G → E → E} {μ ν : Measure E} {c : ℝ≥0∞} {K R : E → E → ℝ≥0∞}

lemma orbit_pick (hF : IsFold act μ ν c) (hR : IsInvariantKernel act R)
    {ℓ : E → ℝ} {ω : G → ℝ} (hω : ∀ g X, ℓ (act g X) = ℓ X + ω g)
    {I : Type} [Nonempty I] (A : E) (p : ℝ → ℝ≥0∞)
    (q : I → E → ℝ) (iq : ∀ i g x, q i (act g x) = q i x)
    (hq : ∀ g y, ∃ i, q i y = ℓ y - ℓ A - ω g)
    (Y : E) (hfin : ∑' g, R Y (act g A) ≠ ∞) :
    ∃ i, ∑' h, K A (act h Y) * p (ℓ (act h Y) - ℓ A - q i (act h Y)) *
        ∑' g, R (act h Y) (act g A) ≤
      ∑' h, K A (act h Y) * ∑' g, R (act h Y) (act g A) * p (ω g) := by
  have hωmul : ∀ g k, ω (g * k) = ω g + ω k := fun g k => by
    have he := hω (g * k) A
    rw [hF.mul, hω, hω] at he
    linarith
  let r := fun g => R Y (act g A)
  let v := fun g => ∑' h, K A (act h Y) * p (ω h + ω g)
  obtain ⟨g,hg⟩ := choice_sum r v hfin
  obtain ⟨i,hi⟩ := hq g Y
  refine ⟨i,?_⟩
  have he (h : G) : ℓ (act h Y) - ℓ A - q i (act h Y) = ω h + ω g := by
    rw [hω,iq,hi];ring
  simp_rw [he,hF.tsum_left' hR, hF.tsum_left hR, hωmul]
  rw [ENNReal.tsum_mul_right]
  refine hg.trans_eq ?_
  unfold r v
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _

end Bulk.RelayShift

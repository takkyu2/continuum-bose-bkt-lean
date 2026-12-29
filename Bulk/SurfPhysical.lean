module

public import Bulk.SurfMiddle

/-! # A uniform excess-density bound for the condensate fraction -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology Fugacity AddOne
variable {h q ξ η u w r₀ M y : ℝ} {P : ℕ → ℝ}

open Ribbon

theorem envelope {ε : ℝ} (he : 0 < ε) :
    ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧ ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ), IsRepulsive v →
    0 < L → 0 < T → ((n+1:ℕ):ℝ)/L^3 * strength v ^ 3 ≤ δ → K ≤ ((n+1:ℕ):ℝ) →
    let r := max 0 (1 - critical*(Real.sqrt T*L)^3 / ((n+1:ℕ):ℝ))
    spatialMoment v L T n 0 ≤ (r+ε)*((n+1:ℕ):ℝ) := by
  have hη := lt_min one_pos he
  have hc := critical_pos
  obtain ⟨a,A,ha,hA,hhot⟩ := hot hη
  obtain ⟨b,B,hb,hB,hmid⟩ := middle (show 0 < critical/ε by positivity) hη (min_le_left _ _)
  refine ⟨min a b,max A B,lt_min ha hb,hA.trans (le_max_left _ _),?_⟩
  intro v L T n hv hL hT hi hn
  obtain ⟨hi,hj⟩ := le_min_iff.mp hi
  obtain ⟨hn,hm⟩ := max_le_iff.mp hn
  by_cases hu : ratio n L T ≤ critical/ε
  · suffices hh : spatialMoment v L T n 0 ≤
        (fraction (Real.sqrt T*L) (n+1) + min 1 ε)*((n+1:ℕ):ℝ) from
      hh.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (min_le_right _ _)) (by positivity))
    rcases le_total (ratio n L T) (critical/2) with h|h
    · exact hhot v L T n hv hL hT hi hn h
    exact hmid v L T n hv hL hT hj hm ⟨h,hu⟩
  have h₁ := (le_div_iff₀ (show 0 < (Real.sqrt T * L)^3 by positivity)).mp
    (le_of_not_ge hu : critical/ε ≤ ((n+1:ℕ):ℝ) / (Real.sqrt T * L)^3)
  have h₂ : critical * (Real.sqrt T*L)^3 / ((n+1:ℕ):ℝ) ≤ ε := by
    rw [div_le_iff₀' (by positivity)]
    rwa [div_mul_eq_mul_div,div_le_iff₀ he] at h₁
  refine (mode_upper hv hL hT n).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  apply le_mul_of_one_le_left (by positivity)
  exact le_trans (show 1 ≤ 1 - critical*(Real.sqrt T*L)^3 / (n+1:ℝ) + ε by
    push_cast at h₂; linarith) (add_le_add (le_max_right _ _) le_rfl)

end Bulk.Surf

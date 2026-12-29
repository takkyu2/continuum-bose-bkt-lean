module

public import Bulk.RatioChemical

/-! # Selecting the number of adjacent pairs at the thermal scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

lemma choose_pairs (ha : 0 < a) (he : 0 < ε) (he' : ε < 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ T : ℝ, 0 < T → T ≤ 1 → ∃ j : ℕ, 0 < j ∧
      Real.exp (-a*√T*j) ≤ ε/4 ∧ Real.exp ((2*θ*√T)*((2*j:ℕ):ℝ)) ≤ 1+ε/4 := by
  let B := -Real.log (ε/4) / a
  have hb : 0 < B := div_pos (neg_pos.mpr (Real.log_neg (by positivity) (by linarith))) ha
  let θ := Real.log (1+ε/4) / (4*(B+1))
  have ht : 0 < θ := div_pos (Real.log_pos (by linarith)) (by positivity)
  refine ⟨θ,ht,fun T hT hs => ?_⟩
  have h := Real.sqrt_pos.mpr hT
  let j := ⌈B / √T⌉₊
  have hj : 0 < j := Nat.ceil_pos.mpr (by positivity)
  have h₁ : B ≤ j * √T := (div_le_iff₀ h).mp (Nat.le_ceil _)
  have h₂ : j * √T ≤ B + 1 := by
    have hc : (j:ℝ) < B/√T + 1 := Nat.ceil_lt_add_one (by positivity)
    have hx := mul_lt_mul_of_pos_right hc h
    rw [add_mul,div_mul_cancel₀ _ h.ne',one_mul] at hx
    linarith [Real.sqrt_le_one.mpr hs]
  refine ⟨j,hj,(Real.le_log_iff_exp_le (by positivity)).mp ?_,
    (Real.le_log_iff_exp_le (by positivity)).mp ?_⟩
  · exact (by linarith only [(div_le_iff₀ ha).mp h₁])
  have hh : θ * (4*(B+1)) = Real.log (1+ε/4) := div_mul_cancel₀ _ (by positivity)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h₂ ht.le,hh]

end Bulk.Cove

module

public import Bulk.MastField

/-! # Choosing the number of periods before the volume limit -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Mast
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck Keel Basin Current Lagoon Hull
open Filter Topology Inlet Cane Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s d b x y u R A H B c δ θ C ε α η : ℝ}
    {n m j k r l : ℕ} {O : Fin m → Space} {p q o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

def cost : ℝ := 4 * (Cane.scale + 1)

lemma cost_pos : 0 < cost := by have := scale_pos;unfold cost;positivity

lemma penalty_bound (he : H + cost ≤ s^2/(8*t)) :
    factor t s ≤ Real.exp (-H) := by
  have hm : cost ≤ Real.exp cost := by linarith [Real.add_one_le_exp cost]
  rw [factor,penalty,show 4*Real.exp (-(s^2/(8*t)))*(Cane.scale+1) =
    cost*Real.exp (-(s^2/(8*t))) by unfold cost;ring]
  refine (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

lemma window (hA : 0 < A) (hs : 0 < s) (hH : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ d t : ℝ, 0 < d → 0 < t → t*d ≤ δ →
      16*t ≤ (A/√d)^2 ∧ factor t (s/√d) ≤ Real.exp (-H) := by
  have := cost_pos
  refine ⟨min 1 (min (A^2/16) (s^2/(8*(H+cost)))),by positivity,min_le_left _ _,?_⟩
  intro d t hd ht he
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (le_min_iff.mp he).2
  constructor
  · rw [div_pow,Real.sq_sqrt hd.le,le_div_iff₀ hd]
    linarith
  refine penalty_bound ?_
  rw [div_pow,Real.sq_sqrt hd.le,le_div_iff₀ (by positivity),le_div_iff₀ hd]
  linarith [(le_div_iff₀ (by positivity)).mp h₂]

lemma rate (hd : 0 < d) (hi : 0 < strength v)
    (hA : 0 < A) (hC : 0 < C) (hε : 0 < ε) (hk : k*(1/T)*d ≤ 1)
    (he : ε*(α*m/√d) ≤ r) :
    α*(C*(m*(d*(A/√d)^3))) +
      (3*(d*strength v/T)*k-(3*strength v+(C*A^3+1)/ε))*r ≤ -(α*m/√d) := by
  rw [Marsh.cubed hd]
  have hp : 3*(d*strength v/T)*k ≤ 3*strength v := by
    simp only [div_eq_mul_inv] at hk ⊢
    linarith [mul_le_mul_of_nonneg_left hk hi.le]
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ (C*A^3+1)/ε by positivity)
  rw [← mul_assoc,div_mul_cancel₀ _ hε.ne'] at hh
  simp only [div_eq_mul_inv] at hp hh ⊢
  linarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) r)]

end Bulk.Mast

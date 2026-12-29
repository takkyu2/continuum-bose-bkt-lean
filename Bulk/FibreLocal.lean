module

public import Bulk.FibreCentre

/-! # A uniform lower bound throughout each fixed multiple of the central width -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


variable {A H d C B : ℝ}

lemma radius (hH : 0 < H) (ha : 0 < a) (hB : (H/a)^2 ≤ B) :
    H * Real.sqrt B ≤ a * B := by
  have hb := (show 0 < (H/a)^2 by positivity).trans_le hB
  have h : H/a ≤ Real.sqrt B := (Real.le_sqrt (by positivity) hb.le).mpr hB
  rw [div_le_iff₀ ha,mul_comm] at h
  exact (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans_eq
    (by rw [mul_assoc,← sq,Real.sq_sqrt hb.le])

theorem lower_centre (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) (hH : 0 < H) :
    ∃ d₀ c : ℝ, 0 < d₀ ∧ 0 < c ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      ∀ w : Wind, Central H (d*L/T) w →
        c/(Real.sqrt (d*L/T))^3 ≤ windProb v L T (n+1) w := by
  obtain ⟨d₀,a,c,C,hd₀,ha,hc,_,h⟩ := Roll.fixed_gaussian hv hi hA
  refine ⟨d₀,c * Real.exp (-(C*H^2)),hd₀,by positivity,fun d T hd hd' hT ht => ?_⟩
  obtain ⟨L₀,hL₀,hp⟩ := h d T hd hd' hT ht
  refine ⟨max L₀ ((H/a)^2*T/d),hL₀.trans (le_max_left _ _),fun L n hL hn hn' w hw => ?_⟩
  obtain ⟨hl,hl'⟩ := max_le_iff.mp hL
  have hL' := (one_pos.trans_le hL₀).trans_le hl
  have hB : 0 < d*L/T := by positivity
  have hr : (H/a)^2 ≤ d*L/T := by
    rw [le_div_iff₀ hT,mul_comm d]
    exact (div_le_iff₀ hd).mp hl'
  have hf := hp L n hl hn hn' _ (by positivity) (radius hH ha hr) w hw
  rw [mul_pow,Real.sq_sqrt hB.le,← mul_assoc,mul_div_cancel_right₀ _ hB.ne'] at hf
  exact hf

lemma ratio (hc : 0 < c) (hC : 0 < C) (hB : 0 < B) {x y : ℝ}
    (hx : x ≤ C/(Real.sqrt B)^3) (hy : c/(Real.sqrt B)^3 ≤ y) : x ≤ max 1 (C/c)*y := by
  calc
    _ ≤ C/(Real.sqrt B)^3 := hx
    _ = C/c * (c/(Real.sqrt B)^3) := by field_simp
    _ ≤ _ := mul_le_mul (le_max_right _ _) hy (by positivity) (by positivity)

end Bulk.Half.Fibre

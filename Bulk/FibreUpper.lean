module

public import Bulk.FibreUniform
public import Bulk.FibreLocal

/-! # A sharp conditional upper bound, uniform over the central window -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


variable {A H d K : ℝ}

lemma big_box (hd : 0 < d) (hL : 1 ≤ L) (h : K/d ≤ L) : K ≤ d*L^3 := by
  rw [div_le_iff₀ hd,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide : (3:ℕ) ≠ 0)) hd.le)

theorem central_test (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) (hH : 0 < H)
    (he : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ w : Wind, Central H (d*L/T) w → 0 < windProb v L T (n+1) w ∧
      ∀ (F : Perm (Fin (n+1)) → ℝ) (k : ℕ) (a : ℝ), Estimate F k a →
        k * cond v L T w F ≤ a + ε*((n+1:ℕ):ℝ)/2 := by
  obtain ⟨d₁,C,hd₁,hC,h₁⟩ := upper_zero hv hi hA
  obtain ⟨d₂,c,hd₂,hc,h₂⟩ := lower_centre hv hi hA hH
  obtain ⟨d₃,K,hd₃,_,h₃⟩ := fixed_test (le_max_left 1 (C/c)) hv hA he
  refine ⟨min (min d₁ d₂) d₃,by positivity,fun d T hd hd' hT ht => ?_⟩
  rw [le_min_iff,le_min_iff] at hd'
  obtain ⟨P,hP,hp⟩ := h₁ d T hd hd'.1.1 hT ht
  obtain ⟨Q,_,hq⟩ := h₂ d T hd hd'.1.2 hT ht
  refine ⟨max P (max Q (K/d)),hP.trans (le_max_left _ _),fun L n hl hn hn' w hw => ?_⟩
  rw [max_le_iff,max_le_iff] at hl
  have hL := hP.trans hl.1
  have hL' := one_pos.trans_le hL
  have hB : 0 < d*L/T := by positivity
  obtain ⟨h₄,h₅⟩ := hp L n hl.1 (by exact_mod_cast hn) (by exact_mod_cast hn')
  have h₆ := hq L n hl.2.1 (by exact_mod_cast hn) (by exact_mod_cast hn')
  have h₇ : 0 < windProb v L T (n+1) w := lt_of_lt_of_le (by positivity) (h₆ w hw)
  exact ⟨h₇,h₃ d L T n hd hd'.2 hL' hT ht (big_box hd hL hl.2.2) hn hn' w h₇
    (ratio hc hC hB h₄ (h₆ 0 (at_zero hH _))) (ratio hc hC hB h₅ (h₆ w hw))⟩

theorem pair_upper (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) (hH : 0 < H)
    (he : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ w : Wind, Central H (d*L/T) w → 0 < windProb v L T (n+1) w ∧
        cond v L T w (fraction (n:=n)) ≤ 1/2+ε := by
  obtain ⟨d₀,hd₀,h⟩ := central_test hv hi hA hH he
  refine ⟨d₀,hd₀,fun d T hd hd' hT ht => ?_⟩
  obtain ⟨P,hP,hp⟩ := h d T hd hd' hT ht
  refine ⟨max P ((4+4/ε)/d),hP.trans (le_max_left _ _),fun L n hl hn hn' w hw => ?_⟩
  rw [max_le_iff] at hl
  obtain ⟨hw',h₁⟩ := hp L n hl.1 hn hn' w hw
  have h₂ := h₁ _ _ _ (pair_estimate n)
  have h₃ := big_box hd (hP.trans hl.1) hl.2
  push_cast at h₂ hn
  have hk : (0:ℝ) < n := by linarith [show 0 < 4/ε by positivity]
  have hx : 4/ε ≤ 2*n := by linarith
  rw [div_le_iff₀ he] at hx
  refine ⟨hw',le_of_mul_le_mul_left ?_ (show 0 < 2*(n:ℝ) by positivity)⟩
  have h₄ : (1:ℝ) ≤ n := by linarith [show 0 < 4/ε by positivity]
  linarith only [h₂,hx,mul_le_mul_of_nonneg_left h₄ he.le,mul_pos he hk]

end Bulk.Half.Fibre

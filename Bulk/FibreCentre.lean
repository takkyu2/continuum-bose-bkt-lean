module

public import Bulk.FluxBase
public import Bulk.RotorFixed
public import Bulk.PinnedPhysicalWind

/-! # A common local scale for the two adjacent particle numbers -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


variable {A H d C B : ℝ}

def Central (H B : ℝ) (w : Wind) := ∀ i, |(w i:ℝ)| ≤ H*Real.sqrt B

lemma at_zero (hH : 0 < H) (B : ℝ) : Central H B 0 := by
  intro i
  simp only [Pi.zero_apply,Int.cast_zero,abs_zero]
  positivity

lemma half_scale (hC : 0 < C) (hB : 0 < B) :
    C / (Real.sqrt (B/2))^3 ≤ 8*C / (Real.sqrt B)^3 := by
  have h : Real.sqrt B ≤ 2*Real.sqrt (B/2) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,Real.sq_sqrt hB.le,Real.sq_sqrt (by positivity)]
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 3) hC.le).trans_eq ?_
  ring

theorem upper_zero (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) :
    ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      windProb v L T n 0 ≤ C/(Real.sqrt (d*L/T))^3 ∧
      windProb v L T (n+1) 0 ≤ C/(Real.sqrt (d*L/T))^3 := by
  obtain ⟨d₀,_,C,_,_,_,hd₀,_,hC,_,_,_,h⟩ :=
    Bulk.Winding.fixed_low hv hi (show 0 < 2*A by positivity)
  refine ⟨d₀,8*C,hd₀,by positivity,fun d T hd hd' hT ht => ?_⟩
  have aux (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ d₀) (ht' : T ≤ 2*A*ρ) :
      ∃ R : ℝ, ∀ (L : ℝ) (n : ℕ), R ≤ L → ρ*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*ρ*L^3 →
        windProb v L T (n+1) 0 ≤ C/(Real.sqrt (ρ*L/T))^3 := by
    obtain ⟨R,_,hR⟩ := h ρ T hρ hρ' hT ht'
    refine ⟨R,fun L n hl hn hn' => ?_⟩
    simpa using ((hR n L hl hn hn').1 0).1
  obtain ⟨R,hR⟩ := aux d hd hd' (by linarith)
  obtain ⟨S,hS⟩ := aux (d/2) (by positivity) (by linarith) (by linarith)
  refine ⟨max (max 1 (4/d)) (max R S), (le_max_left _ _).trans (le_max_left _ _),
    fun L n hL hn hn' => ?_⟩
  rw [max_le_iff,max_le_iff,max_le_iff] at hL
  have hl := one_pos.trans_le hL.1.1
  have hb : 4 ≤ d*L^3 := by
    have h := (div_le_iff₀ hd).mp hL.1.2
    linarith only [h,mul_le_mul_of_nonneg_left (le_self_pow₀ hL.1.1 (by decide : (3:ℕ) ≠ 0)) hd.le]
  have hc : C/(Real.sqrt (d*L/T))^3 ≤ 8*C/(Real.sqrt (d*L/T))^3 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨?_,(hR L n hL.2.1 hn hn').trans hc⟩
  cases n with
  | zero => push_cast at hn;linarith
  | succ n =>
    push_cast at hn hn'
    by_cases he : d*L^3/2 ≤ n+1
    · exact (hR L n hL.2.1 he (by linarith)).trans hc
    · have hx := hS L n hL.2.2 (by linarith) (by linarith)
      rw [show d/2*L/T=d*L/T/2 by ring] at hx
      exact hx.trans (half_scale hC (by positivity))

end Bulk.Half.Fibre

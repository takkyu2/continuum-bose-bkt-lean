module

public import Bulk.TurnTag

/-! # Two distinct labels in one cycle and the macroscopic event -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

open BoseGas2D.Gas (orbit)
variable {n : ℕ} {v : Space → ℝ≥0∞} {L T a c : ℝ}



lemma pair_from_tag (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hc : 0 < c)
    (hn : 0 < n) (hsize : 2 ≤ c*(n+1))
    (h : c ≤ tagMean v L T n (fun k => if c*(n+1) ≤ (k:ℝ) then 1 else 0)) :
    c^2/2 ≤ pairProbability v L T n := by
  rw [pair_identity hv hL hT,le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq (show c^2/2*n = c*n/2*c by ring)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
  unfold tagMean
  rw [← Tag.scale]
  refine Tag.mono hv hL hT fun π => ?_
  generalize (orbit π 0).card = k
  dsimp only
  by_cases ht : c*(n+1) ≤ (k:ℝ)
  · have hk : 1 ≤ k := by exact_mod_cast (show (1:ℝ) ≤ k by linarith)
    rw [ite_eq_left ht,mul_one,Nat.cast_sub hk,Nat.cast_one]
    linarith
  rw [ite_eq_right ht,mul_zero]
  positivity

lemma event_from_tag (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : c ≤ tagMean v L T n (fun k => if c*(n+1) ≤ (k:ℝ) then 1 else 0)) :
    c ≤ boseMean v L T (n+1)
      (fun π _ => if ∃ i, c*(n+1) ≤ ((orbit π i).card:ℝ) then 1 else 0) := by
  unfold tagMean at h
  refine h.trans (Tag.mono hv hL hT fun π => ?_)
  dsimp only
  by_cases ht : c*(n+1) ≤ ((orbit π 0).card:ℝ)
  · rw [ite_eq_left ht,ite_eq_left (show ∃ i, c*(n+1) ≤ ((orbit π i).card:ℝ) from ⟨0,ht⟩)]
  rw [ite_eq_right ht]; split <;> simp

lemma many {ρ : ℝ} (hρ : 1 ≤ ρ) (hc : 0 < c) (h1 : 4 ≤ L) (h2 : 4/c ≤ L)
    (hn : ρ*L^3/2 ≤ n+1) :
    0 < n ∧ 2 ≤ c*(n+1) := by
  have hL : L ≤ L^3 := le_self_pow₀ (by linarith) (by decide)
  have ht : L^3 ≤ ρ * L^3 := le_mul_of_one_le_left (by positivity) hρ
  have hh : 2 ≤ (n:ℝ)+1 := by linarith
  have hn' : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith)
  rw [div_le_iff₀ hc] at h2
  exact ⟨hn',by linarith [mul_le_mul_of_nonneg_left (show L ≤ 2*((n:ℝ)+1) by linarith) hc.le]⟩

end Bulk.Turn

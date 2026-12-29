module

public import Bulk.AgatePair
public import Bulk.EwensPhysical

/-! # Saturation of the probe for a uniformly sampled particle at fixed winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Opal
open MeasureTheory Set Classical Wire Agate Half Half.Flux Half.Fibre
open BoseGas2D.Gas (orbit)
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T A H ε η δ z h c M : ℝ} {n k : ℕ} {w : Wind}
variable {J : Type} [Fintype J] [DecidableEq J]

def label (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (w : Wind) (f : ℝ → ℝ) :=
  meanOn v L T {w} (fullProbe (n:=n) f) / ((n+1:ℕ):ℝ)

lemma pair_le (π : Perm (Fin (n+1))) :
    fraction π ≤ fullProbe (fun x => x) π / ((n+1:ℕ):ℝ) := by
  unfold fraction fullProbe
  rw [Finset.sum_div,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hn : n = 0
  · subst n
    rw [Nat.cast_zero,mul_zero,div_zero]
    positivity
  have hc := (BoseGas2D.Gas.Tag.size π i).1
  have hu : ((orbit π i).card:ℝ) ≤ ((n+1:ℕ):ℝ) := Nat.cast_le.mpr (by
    simpa using Finset.card_le_univ (orbit π i))
  rw [Nat.cast_sub hc,Nat.cast_one,← div_mul_eq_div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hN := Nat.cast_nonneg (n+1) (α:=ℝ)
  have hh := mul_le_mul_of_nonneg_right hu hN
  push_cast at *
  linarith only [hh]

structure Ready (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (w : Wind) (η : ℝ) : Prop where
  rep : IsRepulsive v
  side : 0 < L
  temp : 0 < T
  sector : 0 < Pinned.prob {w} v L T (n+1)
  low : 1/2-η ≤ label v L T n w (fun t => t)
  tests : ∀ (F : Perm (Fin (n+1)) → ℝ) (k : ℕ) (a : ℝ), Estimate F k a →
    k * meanOn v L T {w} F ≤ a + η*((n+1:ℕ):ℝ)/2

theorem ready (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) (hH : 0 < H)
    (he : 0 < η) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ w : Wind, Central H (d*L/T) w → Ready v L T n w η := by
  obtain ⟨d₁,hd₁,h₁⟩ := central_lower hv hi hA hH he
  obtain ⟨d₂,hd₂,h₂⟩ := central_test hv hi hA hH he
  refine ⟨min d₁ d₂,by positivity,fun d T hd hd' hT ht => ?_⟩
  obtain ⟨a,b⟩ := le_min_iff.mp hd'
  obtain ⟨P,hP,hp⟩ := h₁ d T hd a hT ht
  obtain ⟨Q,_,hq⟩ := h₂ d T hd b hT ht
  refine ⟨max P Q,hP.trans (le_max_left _ _),fun L n hL hn hn' w hw => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hL
  have hl := hp L n h1 hn hn' w hw
  obtain ⟨hw',hu⟩ := hq L n h2 hn hn' w hw
  have hL' := (one_pos.trans_le hP).trans_le h1
  rw [← Agate.point] at hw'
  refine ⟨hv,hL',hT,hw',?_,fun F k a hF => by rw [Agate.single];exact hu F k a hF⟩
  rw [← Agate.single] at hl
  refine hl.trans ((mean_mono hv hL' hT hw' (fun π => pair_le π)).trans_eq ?_)
  unfold label
  simp_rw [div_eq_inv_mul,mean_scale]

end Bulk.Opal

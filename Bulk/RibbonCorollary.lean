module

public import Bulk.RibbonEnvelope
public import Bulk.Cycles

/-! # Uniform envelopes for distinct labels, tagged moments and excess lengths -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

open Half
open scoped ENNReal
open BoseGas2D.Gas (orbit)

lemma power_to (k : ℕ) (r : ℝ) :
    (∫ t in (0:ℝ)..r, powerTest k t) = (k:ℝ)⁻¹ * (r^(k+1)/(k+1)) := by
  simp [powerTest,intervalIntegral.integral_const_mul,integral_pow]

lemma excess_to {z r : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r) :
    (∫ t in (0:ℝ)..r, excess z t) = (max 0 (r-z))^2/2 := by
  have hc : Continuous (excess z) := by unfold excess; fun_prop
  have h₁ (b : ℝ) (hb : 0 ≤ b) (h : b ≤ z) :
      (∫ t in (0:ℝ)..b, excess z t) = 0 := by
    have he : (∫ t in (0:ℝ)..b, excess z t) = ∫ _ in (0:ℝ)..b, (0:ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hb] at ht
      exact max_eq_left (sub_nonpos.mpr (ht.2.trans h))
    simpa using he
  rcases le_total r z with h|h
  · rw [h₁ r hr h,max_eq_left (sub_nonpos.mpr h)]
    norm_num
  have h₂ : (∫ t in z..r, excess z t) = ∫ t in z..r, (t-z) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le h] at ht
    exact max_eq_right (sub_nonneg.mpr ht.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 z) (hc.intervalIntegrable z r),h₁ z hz le_rfl,h₂,
    max_eq_right (sub_nonneg.mpr h),
    intervalIntegral.integral_sub ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),integral_id,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem moments {ε : ℝ} (he : 0 < ε) (k : ℕ) (hk : 0 < k) :
    ∃ δ K : ℝ, 0 < δ ∧ 2 ≤ K ∧ ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ),
    IsRepulsive v → 0 < L → 0 < T → ((n+1:ℕ):ℝ)/L^3 * strength v ^ 3 ≤ δ →
    K ≤ ((n+1:ℕ):ℝ) →
    let r := max 0 (1 - critical * (Real.sqrt T*L)^3 / ((n+1:ℕ):ℝ))
    tagMean v L T n (fun j => ((j:ℝ)/((n+1:ℕ):ℝ))^k) ≤ r^(k+1)/(k+1) + ε := by
  have hp : (0:ℝ) < (k:ℝ)⁻¹ := by positivity
  obtain ⟨δ,K,hδ,hK,h⟩ := envelope (mul_pos hp he)
  refine ⟨δ,K,hδ,hK,fun v L T n hv hl ht hi hn => ?_⟩
  have hf := power_probe hk
  have hh := h v L T n hv hl ht hi hn _ hf.zero (fun _ _ => hf.slope) (power_convex k)
  rw [power_to,← mul_add] at hh
  unfold tagMean powerTest at hh
  rw [Tag.scale] at hh
  exact le_of_mul_le_mul_left hh hp

theorem excess_upper {ε : ℝ} (he : 0 < ε) :
    ∃ δ K : ℝ, 0 < δ ∧ 2 ≤ K ∧ ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ),
    IsRepulsive v → 0 < L → 0 < T → ((n+1:ℕ):ℝ)/L^3 * strength v ^ 3 ≤ δ →
    K ≤ ((n+1:ℕ):ℝ) →
    let r := max 0 (1 - critical * (Real.sqrt T*L)^3 / ((n+1:ℕ):ℝ))
    ∀ z : ℝ, 0 ≤ z →
    tagMean v L T n (fun j => max 0 ((j:ℝ)/((n+1:ℕ):ℝ)-z)) ≤ (max 0 (r-z))^2/2 + ε := by
  obtain ⟨δ,K,hδ,hK,h⟩ := envelope he
  refine ⟨δ,K,hδ,hK,fun v L T n hv hl ht hi hn z hz => ?_⟩
  have hf := excess_probe hz
  have hh := h v L T n hv hl ht hi hn _ hf.zero (fun _ _ => hf.slope) (excess_convex z)
  rw [excess_to hz (le_max_left _ _)] at hh
  exact hh

lemma pair_tag {v : Space → ℝ≥0∞} {L T : ℝ} (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T)
    {n : ℕ} (hn : 0 < n) :
    pairProbability v L T n ≤ tagMean v L T n (fun k => (k:ℝ)/((n+1:ℕ):ℝ)) := by
  rw [pair_identity hv hl ht,div_le_iff₀' (by positivity)]
  unfold tagMean
  rw [← Tag.scale]
  refine Tag.mono hv hl ht fun π => ?_
  obtain ⟨hk,hu⟩ := BoseGas2D.Gas.Tag.size π 0
  rw [Fintype.card_fin] at hu
  have hu' : ((orbit π 0).card:ℝ) ≤ ((n+1:ℕ):ℝ) := Nat.cast_le.mpr hu
  dsimp only
  rw [Nat.cast_sub hk,Nat.cast_one,← mul_div_assoc,le_div_iff₀ (by positivity)]
  push_cast at *
  linarith

theorem pair_upper {ε : ℝ} (he : 0 < ε) :
    ∃ δ K : ℝ, 0 < δ ∧ 2 ≤ K ∧ ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ),
    IsRepulsive v → 0 < L → 0 < T → ((n+1:ℕ):ℝ)/L^3 * strength v ^ 3 ≤ δ →
    K ≤ ((n+1:ℕ):ℝ) →
    let r := max 0 (1 - critical * (Real.sqrt T*L)^3 / ((n+1:ℕ):ℝ))
    pairProbability v L T n ≤ r^2/2 + ε := by
  obtain ⟨δ,K,hδ,hK,h⟩ := moments he 1 one_pos
  refine ⟨δ,K,hδ,hK,fun v L T n hv hl ht hi hn => ?_⟩
  have hn' := hK.trans hn
  have hp : 0 < n := by
    have : 2 ≤ n+1 := by exact_mod_cast hn'
    omega
  refine (pair_tag hv hl ht hp).trans ?_
  simpa only [pow_one,Nat.cast_one,one_add_one_eq_two] using h v L T n hv hl ht hi hn

end Bulk.Ribbon

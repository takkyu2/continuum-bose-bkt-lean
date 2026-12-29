module

public import Bulk.DenseRound

/-! # Fitting a large decrement without paying a macroscopic rounding cost -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

variable {B Y δ : ℝ} {K i : ℕ}

lemma fit (hρ : 0 < ρ) (hL : 0 < L) (hB : 1 ≤ B)
    (hK : 16 ≤ K) (hδ : 7 ≤ δ*K) (hb : (i:ℝ) * K^3 ≤ ρ * L^3 / 8)
    (hi : B^3 * ρ ≤ i) :
    ∃ k : ℕ, 0 < k ∧ B ≤ L/k ∧ L/k ≤ L/16 ∧
      (i:ℝ) ≤ 1/8 * ρ * (L/k)^3 ∧ 1/8 * ρ * (L/k)^3 ≤ (1+δ)*i ∧
      1/8 * ρ * (L/k)^3 ≤ ρ * L^3 / 8 := by
  have hi0 : 0 < (i:ℝ) := by
    have := one_pos.trans_le hB
    exact (by positivity : 0 < B^3 * ρ).trans_le hi
  obtain ⟨k,hk,ha,hb⟩ := choose_count hi0 (by positivity) hK hδ hb
  have hk' : (16:ℝ) ≤ k := by exact_mod_cast hK.trans hk
  have hk0 : (0:ℝ) < k := by linarith
  have he : ρ * L^3 / 8 / k^3 = 1/8 * ρ * (L/k)^3 := by ring
  rw [he] at ha hb
  have hl : L/k ≤ L := div_le_self hL.le (by linarith)
  refine ⟨k,by omega,?_,by gcongr,ha,hb,?_⟩
  · refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
    apply (mul_le_mul_iff_left₀ hρ).mp
    linarith [mul_nonneg hρ.le (by positivity : 0 ≤ (L/k)^3)]
  · exact le_trans (show 1/8 * ρ * (L/k)^3 ≤ 1/8 * ρ * L^3 by gcongr) (by linarith)

lemma choose_sizes (hδ : 0 < δ) :
    ∃ K : ℕ, 16 ≤ K ∧ 7 ≤ δ*K := by
  obtain ⟨k,hk⟩ := exists_nat_gt (7/δ)
  refine ⟨max 16 k,le_max_left _ _,?_⟩
  rw [← div_le_iff₀' hδ]
  exact hk.le.trans (Nat.cast_le.mpr (le_max_right _ _))

end Bulk.Dense

module

public import Bulk.RemovalEnergy

/-! # Pressure estimate for the full ideal box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal


open Removal

theorem ideal_small [ThermalWindow] : ∃ C : ℝ, 0 < C ∧ ∀ {L T ρ u : ℝ} {n : ℕ},
    0 < T → T ≤ u → 1 ≤ L → 1 ≤ u → thermal (2*T) ≤ u → C * u ≤ ρ →
    (n:ℝ) ≤ 4 * ρ * L^3 →
    boseRegion L n Set.univ 0 (1/T/2) ≤ ENNReal.ofReal (Real.exp (5 * (ρ*L^3))) := by
  obtain ⟨C,hC,h⟩ := exists_ideal
  refine ⟨C,hC,fun {L T ρ u n} hT hTu hL hu ht hρ hn => ?_⟩
  have hi := h L T u 1 Set.univ univ (by linarith) hT hTu hL hu ht MeasurableSet.univ
    (by simp) (fun x _ => mem_univ _) (n+1)
  have hj := (single_le_sum (f := fun (i : ℕ) => ENNReal.ofReal (Real.exp (-i)) *
    boseRegion L i Set.univ 0 (1/T/2)) (fun _ _ => zero_le) (mem_range.mpr (Nat.lt_succ_self n))).trans hi
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,one_pow,Nat.cast_one,
    div_one,one_mul] at hj
  calc
    _ = ENNReal.ofReal (Real.exp n) * (ENNReal.ofReal (Real.exp (-n)) *
        boseRegion L n Set.univ 0 (1/T/2)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
        add_neg_cancel,Real.exp_zero,ENNReal.ofReal_one,one_mul]
    _ ≤ _ := by
      refine (mul_le_mul_right hj _).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_le_exp]
      linarith only [hn,mul_le_mul_of_nonneg_right hρ (pow_nonneg (by linarith : 0 ≤ L) 3)]

end Bulk.Local

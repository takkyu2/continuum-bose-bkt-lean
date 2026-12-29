module

public import Gas.Tilted

/-! # All-angle bounds on the exact canonical free energy -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Disk

open Limit Cut Analytic

variable {ρ L t T : ℝ} {n : ℕ}

theorem wt_summable (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (n : ℕ) :
    Summable (wt ρ L t (n := n)) := by
  simpa using (total_moment hρ hL ht n 0 0).1

theorem sum_move {f : Move n → ℝ} (hf : Summable f) :
    ∑' g, f g = ∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 2 → ℤ, f ⟨π, u⟩ := by
  have h : Summable (fun p => f ((moveEquiv n).symm p)) :=
    hf.comp_injective (moveEquiv n).symm.injective
  rw [← (moveEquiv n).symm.tsum_eq f, h.tsum_prod, tsum_fintype]
  rfl

def char (ρ L t : ℝ) (n : ℕ) (z : Plane) (s : ℝ) : ℝ :=
  ∑' g : Move n, wt ρ L t g * Real.cos (s * projected z g.shift)

theorem summable_cos (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (z : Plane) (s : ℝ) :
    Summable fun g : Move n => wt ρ L t g * Real.cos (s * projected z g.shift) := by
  refine Summable.of_norm_bounded (wt_summable hρ hL ht n) fun g => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_pos ρ L ht g)]
  exact mul_le_of_le_one_right (wt_pos ρ L ht g) (Real.abs_cos_le_one _)

theorem char_eq (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Plane) (θ : ℝ) :
    (twistedZ ρ L T n z θ).re = (n ! : ℝ)⁻¹ * char ρ L (1/T) n z θ := by
  rw [Turn.series ρ hL hT, char, sum_move (summable_cos hρ hL (one_div_pos.mpr hT) n z θ)]
  rfl

theorem char_zero (ρ L t : ℝ) (n : ℕ) (z : Plane) :
    char ρ L t n z 0 = ∑' g : Move n, wt ρ L t g := by simp [char]

theorem gaussian_bounds (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Plane) (θ : ℝ) :
    Real.exp (-(n * (1/T) * ‖z‖ ^ 2 / L ^ 2) * θ ^ 2) *
        (partitionFunction (disk ρ) L T n 0).re ≤ (twistedZ ρ L T n z θ).re ∧
      (twistedZ ρ L T n z θ).re ≤ (partitionFunction (disk ρ) L T n 0).re := by
  rw [← Turn.zero ρ hL hT n z, char_eq hρ hL hT, char_eq hρ hL hT, char_zero, mul_left_comm]
  have ht := one_div_pos.mpr hT
  have hf : 0 ≤ (n ! : ℝ)⁻¹ := by positivity
  refine ⟨mul_le_mul_of_nonneg_left ?_ hf, mul_le_mul_of_nonneg_left ?_ hf⟩
  · exact gaussian (X := fun g : Move n => projected z g.shift)
      (wt_pos ρ L ht) (fun r => (total_moment hρ hL ht n z r).1)
      (compensated_positive hρ hL ht n z) θ
  · exact (summable_cos hρ hL ht n z θ).tsum_le_tsum
      (fun g => mul_le_of_le_one_right (wt_pos _ _ ht g) (Real.cos_le_one _)) (wt_summable hρ hL ht n)

theorem all_angles {ρ L T : ℝ} (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T)
    (n : ℕ) (z : Plane) (θ : ℝ) :
    0 < (twistedZ ρ L T n z θ).re ∧
    0 ≤ -T * Real.log ((twistedZ ρ L T n z θ).re / (partitionFunction (disk ρ) L T n 0).re) ∧
    -T * Real.log ((twistedZ ρ L T n z θ).re / (partitionFunction (disk ρ) L T n 0).re) ≤
      n / L ^ 2 * ‖z‖ ^ 2 * θ ^ 2 := by
  have h := partition_pos hρ hL hT n
  obtain ⟨ha,hb⟩ := gaussian_bounds hρ hL hT n z θ
  have hp := (mul_pos (Real.exp_pos _) h).trans_le ha
  refine ⟨hp, mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hT.le)
    (Real.log_nonpos (div_pos hp h).le ((div_le_one h).mpr hb)), ?_⟩
  have he := Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ h).mpr ha)
  rw [Real.log_exp] at he
  refine (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hT.le)).trans_eq ?_
  field_simp

end BoseGas2D.Gas.Disk

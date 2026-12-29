module

public import Bulk.TwistTilted

/-! # All-angle bounds on the exact canonical free energy -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace Bulk.Vector

open Kernel Limit Cut BoseGas2D.Gas.Analytic

variable {V : Space → ℝ≥0∞} {L t T : ℝ} {n : ℕ}

theorem wt_summable (hV : IsRepulsive V) (hL : 0 < L) (ht : 0 < t) (n : ℕ) :
    Summable (wt V L t (n := n)) := by
  simpa using (total_moment hV hL ht n 0 0).1

theorem sum_move {f : Move n → ℝ} (hf : Summable f) :
    ∑' g, f g = ∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 3 → ℤ, f ⟨π, u⟩ := by
  have h : Summable (fun p => f ((moveEquiv n).symm p)) :=
    hf.comp_injective (moveEquiv n).symm.injective
  rw [← (moveEquiv n).symm.tsum_eq f, h.tsum_prod, tsum_fintype]
  rfl

def char (V : Space → ℝ≥0∞) (L t : ℝ) (n : ℕ) (z : Space) (s : ℝ) : ℝ :=
  ∑' g : Move n, wt V L t g * Real.cos (s * projected z g.shift)

theorem summable_cos (hV : IsRepulsive V) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (z : Space) (s : ℝ) :
    Summable fun g : Move n => wt V L t g * Real.cos (s * projected z g.shift) := by
  refine Summable.of_norm_bounded (wt_summable hV hL ht n) fun g => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_pos hV L ht g)]
  exact mul_le_of_le_one_right (wt_pos hV L ht g) (Real.abs_cos_le_one _)

theorem char_eq (hV : IsRepulsive V) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space) (θ : ℝ) :
    (twistedZ V L T n z θ).re = (n ! : ℝ)⁻¹ * char V L (1/T) n z θ := by
  rw [series hV.measurable hL hT, char, sum_move (summable_cos hV hL (one_div_pos.mpr hT) n z θ)]
  rfl

theorem char_zero (V : Space → ℝ≥0∞) (L t : ℝ) (n : ℕ) (z : Space) :
    char V L t n z 0 = ∑' g : Move n, wt V L t g := by simp [char]

theorem gaussian_bounds (hV : IsRepulsive V) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space) (θ : ℝ) :
    Real.exp (-(n * (1/T) * ‖z‖ ^ 2 / L ^ 2) * θ ^ 2) *
        (partitionFunction V L T n 0).re ≤ (twistedZ V L T n z θ).re ∧
      (twistedZ V L T n z θ).re ≤ (partitionFunction V L T n 0).re := by
  rw [← zero hV.measurable hL hT n z, char_eq hV hL hT, char_eq hV hL hT, char_zero, mul_left_comm]
  have ht := one_div_pos.mpr hT
  have hf : 0 ≤ (n ! : ℝ)⁻¹ := by positivity
  refine ⟨mul_le_mul_of_nonneg_left ?_ hf, mul_le_mul_of_nonneg_left ?_ hf⟩
  · exact gaussian (X := fun g : Move n => projected z g.shift)
      (wt_pos hV L ht) (fun r => (total_moment hV hL ht n z r).1)
      (compensated_positive hV hL ht n z) θ
  · exact (summable_cos hV hL ht n z θ).tsum_le_tsum
      (fun g => mul_le_of_le_one_right (wt_pos hV L ht g) (Real.cos_le_one _)) (wt_summable hV hL ht n)

theorem all_angles {V : Space → ℝ≥0∞} {L T : ℝ} (hV : IsRepulsive V) (hL : 0 < L) (hT : 0 < T)
    (n : ℕ) (z : Space) (θ : ℝ) :
    0 < (twistedZ V L T n z θ).re ∧
    0 ≤ -T * Real.log ((twistedZ V L T n z θ).re / (partitionFunction V L T n 0).re) ∧
    -T * Real.log ((twistedZ V L T n z θ).re / (partitionFunction V L T n 0).re) ≤
      n / L ^ 2 * ‖z‖ ^ 2 * θ ^ 2 := by
  have h := Tag.partition_pos hV hL hT n
  obtain ⟨ha,hb⟩ := gaussian_bounds hV hL hT n z θ
  have hp := (mul_pos (Real.exp_pos _) h).trans_le ha
  refine ⟨hp, mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hT.le)
    (Real.log_nonpos (div_pos hp h).le ((div_le_one h).mpr hb)), ?_⟩
  have he := Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ h).mpr ha)
  rw [Real.log_exp] at he
  refine (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hT.le)).trans_eq ?_
  field_simp

end Bulk.Vector

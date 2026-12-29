module

public import Bulk.GustWeight

/-! # Truncating the squared winding without a volume-dependent error -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gust
open MeasureTheory Cut Bulk.Vector Half.Flux
open scoped ENNReal Nat

variable {n k : ℕ} {v : Space → ℝ≥0∞} {L T d t r A ε c η M δ : ℝ} {z : Space}

def envelope (v : Space → ℝ≥0∞) (L T : ℝ) (z : Space) (g : Move n) :=
  6 * (wt v L (1/T) g * Real.exp (scale L T n * projected z g.shift)
    + wt v L (1/T) g * Real.exp (-scale L T n * projected z g.shift))

lemma envelope_sum (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T) (hn : 0 < n) (hz : ‖z‖ = 1) :
    Summable (envelope v L T z (n:=n)) ∧
    (∑' g : Move n, envelope v L T z g) ≤ 12 * Real.exp 1 * ∑' g : Move n, wt v L (1/T) g := by
  have ht' := one_div_pos.mpr ht
  have hp := (total_moment hv hl ht' n z (scale L T n)).1
  have hm := (total_moment hv hl ht' n z (-scale L T n)).1
  refine ⟨(hp.add hm).mul_left 6,?_⟩
  have h₁ := gaussian hv hl ht' n z (scale L T n)
  have h₂ := gaussian hv hl ht' n z (-scale L T n)
  rw [factor_eq hl ht hn hz] at h₁
  rw [neg_sq,factor_eq hl ht hn hz] at h₂
  unfold envelope
  rw [tsum_mul_left,hp.tsum_add hm]
  linarith

lemma fourth (hv : IsRepulsive v) (ht : 0 < T) (L : ℝ) (g : Move n) (z : Space) :
    wt v L (1/T) g * (square L T n z (∑ i, g.shift i))^2 ≤ envelope v L T z g := by
  rw [square_eq ht, envelope, neg_mul]
  exact (mul_le_mul_of_nonneg_left (power_exp _) (wt_pos hv L (one_div_pos.mpr ht) g)).trans_eq (by ring)

def clip (M x : ℝ) := min x M/M

lemma clip_range (hm : 0 < M) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ clip M x ∧ clip M x ≤ 1 :=
  ⟨div_nonneg (le_min hx hm.le) hm.le,(div_le_one hm).mpr (min_le_right _ _)⟩

lemma clip_error (hm : 0 < M) {x f : ℝ} (hx : 0 ≤ x) (hf : 0 ≤ f ∧ f ≤ 1) :
    0 ≤ x*f - M*(clip M x*f) ∧ x*f - M*(clip M x*f) ≤ x^2/M := by
  rw [clip,← mul_assoc,mul_div_cancel₀ _ hm.ne',← sub_mul]
  refine ⟨mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) hf.1,
    (mul_le_of_le_one_right (sub_nonneg.mpr (min_le_left _ _)) hf.2).trans ?_⟩
  rcases le_total x M with h|h
  · rw [min_eq_left h,sub_self]
    positivity
  rw [min_eq_right h,le_div_iff₀ hm]
  nlinarith [mul_le_mul_of_nonneg_left h hx]

end Bulk.Gust

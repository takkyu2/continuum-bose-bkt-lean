module

public import Bulk.GustSum

/-! # Uniform integrability of the directional response weight -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gust
open MeasureTheory Cut Bulk.Vector Half.Flux
open scoped ENNReal Nat

variable {n k : ℕ} {v : Space → ℝ≥0∞} {L T d t r A ε c η M δ : ℝ} {z : Space}

variable {F : Score n}

lemma load_gap (hv : IsRepulsive v) (ht : 0 < T) (hF : Good F) (hm : 0 < M)
    (g : Move n) (L : ℝ) (z : Space) :
    0 ≤ load v L T (tilt L T z F) g - M * load v L T (small L T M z F) g ∧
    load v L T (tilt L T z F) g - M * load v L T (small L T M z F) g ≤ envelope v L T z g / M := by
  have hw := wt_pos hv L (one_div_pos.mpr ht) g
  have hx := square_nn (L:=L) ht n z (∑ i, g.shift i)
  have h := clip_error hm hx (hF (∑ i, g.shift i) g.perm)
  unfold load tilt small
  rw [mul_left_comm M,← mul_sub]
  refine ⟨mul_nonneg hw h.1,(mul_le_mul_of_nonneg_left h.2 hw).trans ?_⟩
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (fourth hv ht L g z) hm.le

lemma truncate (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T)
    (hn : 0 < n) (hz : ‖z‖ = 1) (hF : Good F) (hm : 0 < M) :
    0 ≤ mean v L T (tilt L T z F) - M * mean v L T (small L T M z F) ∧
    mean v L T (tilt L T z F) - M * mean v L T (small L T M z F) ≤ 12 * Real.exp 1 / M := by
  have hs := (hF.small ht hm L z).sums hv hl ht
  have hx := hF.tilt_sums hv hl ht z
  obtain ⟨he,he'⟩ := envelope_sum hv hl ht hn hz
  have hw := Z_pos hv hl ht n
  let B := mean v L T (tilt L T z F) - M * mean v L T (small L T M z F)
  suffices 0 ≤ B * Z v L T n ∧ B * Z v L T n ≤ 12 * Real.exp 1/M * Z v L T n from
    ⟨nonneg_of_mul_nonneg_left this.1 hw,le_of_mul_le_mul_right this.2 hw⟩
  unfold B
  rw [sub_mul,mul_assoc M,mean_Z hv hl ht hx,mean_Z hv hl ht hs,← tsum_mul_left,
    ← hx.tsum_sub (hs.mul_left M)]
  refine ⟨tsum_nonneg fun g => (load_gap hv ht hF hm g L z).1,?_⟩
  refine (Summable.tsum_le_tsum (fun g => (load_gap hv ht hF hm g L z).2)
    (hx.sub (hs.mul_left M)) (he.div_const M)).trans ?_
  rw [tsum_div_const,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right he' hm.le

lemma pass {a b c d e : ℝ} (hm : 0 < M) (h₁ : 0 ≤ a - M*b ∧ a - M*b ≤ e)
    (h₂ : 0 ≤ c - M*d ∧ c - M*d ≤ e) (h₃ : |b-d| ≤ η) :
    |a-c| ≤ M*η + e := by
  have h := abs_le.mp h₃
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h.1 hm.le,mul_le_mul_of_nonneg_left h.2 hm.le]

end Bulk.Gust

module

public import Bulk.OpalReady
public import Bulk.OrderShort

/-! # Sizes seen by uniform sampling with one winding held fixed -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Opal
open MeasureTheory Set Classical Wire Agate Half Half.Flux Half.Fibre
open BoseGas2D.Gas (orbit)
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T A H ε η δ z h c M : ℝ} {n k : ℕ} {w : Wind}
variable {J : Type} [Fintype J] [DecidableEq J]

variable {f g : ℝ → ℝ}

lemma add (f g : ℝ → ℝ) :
    label v L T n w (fun t => f t + g t) = label v L T n w f + label v L T n w g := by
  unfold label fullProbe
  simp only [Finset.sum_add_distrib,mean_add,add_div]

lemma scale (c : ℝ) (f : ℝ → ℝ) :
    label v L T n w (fun t => c * f t) = c * label v L T n w f := by
  unfold label fullProbe
  simp only [← Finset.mul_sum,mean_scale,mul_div_assoc]

lemma mono (hr : Ready v L T n w η) (hfg : ∀ x, f x ≤ g x) :
    label v L T n w f ≤ label v L T n w g := by
  refine div_le_div_of_nonneg_right
    (mean_mono hr.rep hr.side hr.temp hr.sector fun π => ?_) (by positivity)
  exact Finset.sum_le_sum fun i _ => hfg _

lemma bound (hr : Ready v L T n w η) (he : 0 < η) (hf : Probe f)
    (hc : ConvexOn ℝ (Icc 0 1) (fun t => t * f t)) :
    label v L T n w f ≤ (∫ t in (0:ℝ)..1, f t) + η := by
  have h₁ := hr.tests _ _ _ (probe_estimate n hf hc)
  rw [Nat.cast_one,one_mul] at h₁
  refine (div_le_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))).mpr ?_
  linarith only [h₁,mul_nonneg he.le (Nat.cast_nonneg (n+1) (α:=ℝ))]

lemma small_mean (hr : Ready v L T n w η) (z : ℝ) :
    meanOn v L T {w} (fun π : Perm (Fin (n+1)) => PD.short (orbit π) z) +
      label v L T n w (Pearl.tail z) = 1 := by
  unfold label fullProbe
  rw [div_eq_inv_mul,← mean_scale,← mean_add]
  simp_rw [PD.short_eq]
  exact mean_const hr.sector _

end Bulk.Opal

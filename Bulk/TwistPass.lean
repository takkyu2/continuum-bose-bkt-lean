module

public import Bulk.TwistDiagonal
public import Bulk.TwistAngles
public import Bulk.LimitLower

/-! # Removing the time grid with a bounded winding observable -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal Nat

namespace Bulk.Vector

open Limit BoseGas2D.Gas.Phase BoseGas2D.Planar

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

theorem trace_loss (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space) :
    closedSum L n (tariff z) (planeKernel v L (1/T)) =
      (partitionFunction v L T n 0).re - (twistedZ v L T n z (2*Real.pi)).re := by
  have := isFiniteMeasure_cellVol hL n
  have ht := one_div_pos.mpr hT
  have hk := isDominated_planeKernel (ι := Fin n) hv L ht
  rw [partitionFunction_zero hv hL hT,Complex.ofReal_re,series hv hL hT,
    closedSum,closedSum,shiftSum,shiftSum,← mul_sub,← Finset.sum_sub_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => ?_)
  have hs : Summable fun u => wTrace v L (1/T) π u * Real.cos (2*Real.pi*projected z u) := by
    refine Summable.of_norm_bounded ((isFrame_closed hL n π).summable_shiftTrace hk hL ht) ?_
    intro u
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pos hv _ hT _ _)]
    exact mul_le_of_le_one_right (pos hv _ hT _ _) (Real.abs_cos_le_one _)
  rw [← ((isFrame_closed hL n π).summable_weight hk hL ht isWeight_one).tsum_sub hs]
  refine tsum_congr fun u => ?_
  rw [tariff,loss,wave,TurnExp.re_eTurn_coe,mul_neg,Real.cos_neg]
  unfold wTrace
  ring

theorem pass_from (m₀ : ℕ) (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (z : Space) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ m : ℕ, m₀ ≤ m → ∃ p₀ : ℕ, ∀ p ≥ p₀,
      diagonal v L T m (2^p-1) n (fun _ => 1) ≤
        diagonal v L T m (2^p-1) n (tariff z) +
          ENNReal.ofReal q * diagonal v L T m (2^p-1) n (fun _ => 1)) :
    (twistedZ v L T n z (2*Real.pi)).re ≤ q * (partitionFunction v L T n 0).re := by
  have ht := one_div_pos.mpr hT
  let F := fun K => closedSum L n (tariff z) K + q * closedSum L n (fun _ => 1) K -
    closedSum L n (fun _ => 1) K
  have hf : 0 ≤ F (planeKernel v L (1/T)) := by
    refine LimitLower.nonneg_of_dyadic_from m₀ hv L ht (F := F) ?_ ?_
    · intro Ks K hK hlim
      have h₁ := tendsto_closedSum hL ht isWeight_one hK hlim
      exact ((tendsto_closedSum hL ht (isWeight_tariff z) hK hlim).add (h₁.const_mul q)).sub h₁
    intro m hm
    obtain ⟨p₀,hp₀⟩ := h m hm
    refine ⟨p₀, fun p hp => sub_nonneg.mpr ?_⟩
    have hn : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hk := isDominated_gridKernel (ι := Fin n) hv L ht m (2^p-1)
    have hn1 := closedSum_nonneg (L := L) hk fun _ => zero_le_one
    have hn2 := closedSum_nonneg (L := L) hk (wt := tariff z) fun _ => loss_nonneg _
    refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg hn2 (mul_nonneg hq hn1))).mp ?_
    rw [ENNReal.ofReal_add hn2 (mul_nonneg hq hn1),ENNReal.ofReal_mul hq,
      ← ENNReal.mul_le_mul_iff_right hn (ENNReal.natCast_ne_top _),mul_add,
      mul_left_comm (n ! : ℝ≥0∞) (ENNReal.ofReal q)]
    have H := hp₀ p hp
    rw [diagonal_eq hv hL hT m _ isWeight_one (fun _ => zero_le_one),
      diagonal_eq hv hL hT m _ (isWeight_tariff z) (fun _ => loss_nonneg _)] at H
    exact H
  unfold F at hf
  rw [trace_loss hv hL hT,partitionFunction_zero hv hL hT,Complex.ofReal_re] at hf
  rw [partitionFunction_zero hv hL hT,Complex.ofReal_re]
  linarith

theorem pass (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (z : Space) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ p₀ : ℕ, ∀ p ≥ p₀,
      diagonal v L T m (2^p-1) n (fun _ => 1) ≤
        diagonal v L T m (2^p-1) n (tariff z) +
          ENNReal.ofReal q * diagonal v L T m (2^p-1) n (fun _ => 1)) :
    (twistedZ v L T n z (2*Real.pi)).re ≤ q * (partitionFunction v L T n 0).re :=
  pass_from 1 hv hL hT z hq h

end Bulk.Vector

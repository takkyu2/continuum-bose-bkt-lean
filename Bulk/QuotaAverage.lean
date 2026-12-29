module

public import Bulk.QuotaHalf

/-! # A fixed number of trials from many time segments -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical BoseGas2D.Gas.Block BoseGas2D.Gas.Cut
open scoped ENNReal

variable {z : Space} {u v J r s t : ℕ} {f : ℝ → ℝ}
    {G E : Type} [Group G] [Countable G] [MeasurableSpace E]
    {act : G → E → E} {ω : G → ℝ} {μ ν : Measure E} {c : ℝ≥0∞}
    {K M R H Q D V : E → E → ℝ≥0∞} {P Y : ℕ → E → E → ℝ≥0∞}

lemma quota_average [SFinite ν] (hF : IsFold act μ ν c) (hk : ∀ i, IsInvariantKernel act (Y i))
    (hf : ∀ i A B, mass act (Y i) A B ≠ ∞)
    (hω : ∀ h k, ω (h*k) = ω h + ω k)
    (hcomp : ∀ i k, 1 ≤ i → 1 ≤ k → ∀ A B, Y (i+k) A B = ∫⁻ x, Y i A x * Y k x B ∂μ)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hJ : t*r < J)
    (hH : Covers z u ω act (Y r) H)
    (hz : (∫⁻ A, mass act (Y J) A A ∂ν) ≠ ∞)
    (hE : ENNReal.ofReal (3/4:ℝ) * pair ν (mass act (Y r)) (mass act (Y (J-r))) ≤
      pair ν H (mass act (Y (J-r))))
    (hp : Cost z (((t+1)/2)*u) f) :
    ENNReal.ofReal (1/2:ℝ) * (∫⁻ A, mass act (Y J) A A ∂ν) ≤
      ∫⁻ A, ∑' g, Y J A (act g A) * ENNReal.ofReal (f (ω g)) ∂ν := by
  have hj := (Nat.le_mul_of_pos_left r ht).trans_lt hJ
  have hc := hcomp r (J-r) hr (by omega)
  rw [Nat.add_sub_of_le hj.le] at hc
  have hZ : c * (∫⁻ A, mass act (Y J) A A ∂ν) =
      pair ν (mass act (Y r)) (mass act (Y (J-r))) := by
    rw [← lintegral_const_mul' _ _ hF.ne_top]
    exact lintegral_congr fun A => mass_chain hF (hk r) (hk (J-r)) hc A A
  have h := (mul_le_mul_right hE _).trans
    (quota_trace hF hk hf hω hcomp hr ht hJ hH (half_test hp))
  rw [← hZ,mul_left_comm (ENNReal.ofReal (3/4:ℝ)) c,mul_left_comm (t:ℝ≥0∞) c,
    ENNReal.mul_le_mul_iff_right hF.ne_zero hF.ne_top,half_total hF (hk J) hp.nn] at h
  exact half_recover ht hz h

end Bulk.Roll

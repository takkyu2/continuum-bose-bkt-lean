module

public import Bulk.QuotaMean
public import Bulk.RotorConnect

/-! # Adding expected counts while retaining correlations across segments -/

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

lemma Pays.product {a b : G → ℝ≥0∞} {U V : ℝ≥0∞}
    (ha : Pays z u s ω a U) (hb : Pays z u t ω b V) (hs : 1 ≤ s)
    (hfin : (∑' g, a g) ≠ ∞) (hω : ∀ h k, ω (h*k) = ω h + ω k)
    (hf : Quota z u (s+t) f) :
    U * (∑' k, b k) + (∑' h, a h) * V ≤
      ∑' k, b k * ∑' h, a h * ENNReal.ofReal (f (ω (h*k))) := by
  by_cases hP : (∑' g, a g) = 0
  · have hU : U = 0 := nonpos_iff_eq_zero.mp (by simpa [hP] using ha.le)
    simp [hP,hU]
  obtain ⟨g,hg,he⟩ := ha.average hs hf hfin hP
  refine (add_le_add le_rfl (mul_le_mul_right (hb _ hg) _)).trans_eq ?_
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
  refine tsum_congr fun k => ?_
  rw [mul_comm U,mul_left_comm (∑' h, a h),← mul_add,he]
  simp_rw [hω]

structure Transfers (z : Space) (u t : ℕ) (ω : G → ℝ) (act : G → E → E)
    (K H : E → E → ℝ≥0∞) : Prop where
  meas : Measurable (Function.uncurry H)
  bound : ∀ A B, Pays z u t ω (fun g => K A (act g B)) (H A B)

lemma Covers.start (hH : Covers z u ω act K H) :
    Transfers z u 1 ω act K H := ⟨hH.meas,fun A B => (hH.bound A B).start⟩

lemma Transfers.conv_le (hH : Transfers z u s ω act K H) (hQ : Transfers z u t ω act M Q)
    (hs : 1 ≤ s) (hF : IsFold act μ ν c) (hk : IsInvariantKernel act K) (hm : IsInvariantKernel act M)
    (hfin : ∀ A B, mass act K A B ≠ ∞) (hω : ∀ h k, ω (h*k) = ω h + ω k)
    (hR : ∀ A B, R A B = ∫⁻ Y, K A Y * M Y B ∂μ)
    (A B : E) (hf : Quota z u (s+t) f) :
    conv ν H (mass act M) A B + conv ν (mass act K) Q A B ≤
        c * (∑' g, R A (act g B) * ENNReal.ofReal (f (ω g))) := by
  rw [fold_chain hF hk hm hR A B (fun g => ENNReal.ofReal (f (ω g)))]
  refine (le_lintegral_add _ _).trans (lintegral_mono fun Y => ?_)
  exact (hH.bound A Y).product (hQ.bound Y B) hs (hfin A Y) hω hf

lemma Transfers.chain [SFinite ν] (hH : Transfers z u s ω act K H) (hQ : Transfers z u t ω act M Q)
    (hs : 1 ≤ s) (hF : IsFold act μ ν c) (hk : IsInvariantKernel act K) (hm : IsInvariantKernel act M)
    (hfin : ∀ A B, mass act K A B ≠ ∞) (hω : ∀ h k, ω (h*k) = ω h + ω k)
    (hR : ∀ A B, R A B = ∫⁻ Y, K A Y * M Y B ∂μ) :
    ∃ V, Transfers z u (s+t) ω act R V ∧ ∀ A B, c * V A B =
      conv ν H (mass act M) A B + conv ν (mass act K) Q A B := by
  refine ⟨fun A B => (conv ν H (mass act M) A B + conv ν (mass act K) Q A B) / c,
    ⟨((measurable_conv ν hH.meas (measurable_mass hF hm)).add
      (measurable_conv ν (measurable_mass hF hk) hQ.meas)).div_const _,?_⟩,
    fun _ _ => ENNReal.mul_div_cancel hF.ne_zero hF.ne_top⟩
  intro A B p hp
  rw [← ENNReal.mul_le_mul_iff_right hF.ne_zero hF.ne_top,
    ENNReal.mul_div_cancel hF.ne_zero hF.ne_top]
  exact hH.conv_le hQ hs hF hk hm hfin hω hR A B hp

end Bulk.Roll

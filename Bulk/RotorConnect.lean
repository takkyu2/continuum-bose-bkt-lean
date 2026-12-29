module

public import Bulk.RotorAtoms
public import Gas.Propagation

/-! # Composition of lower bounds with a folded intermediate endpoint -/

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

structure Covers (z : Space) (u : ℕ) (ω : G → ℝ) (act : G → E → E)
    (K H : E → E → ℝ≥0∞) : Prop where
  meas : Measurable (Function.uncurry H)
  bound : ∀ A B, Credits z u ω (fun g => K A (act g B)) (H A B)

omit [Group G] [Countable G] in
lemma Covers.le (hH : Covers z u ω act K H) (A B : E) :
    H A B ≤ mass act K A B := (hH.bound A B).le

lemma covers_zero (hF : IsFold act μ ν c) (hk : IsInvariantKernel act K) (z : Space) (ω : G → ℝ) :
    Covers z 0 ω act K (mass act K) :=
  ⟨measurable_mass hF hk,fun _ _ => credits_zero _ _ _⟩

lemma Covers.conv_le (hH : Covers z u ω act K H) (hQ : Covers z v ω act M Q)
    (hF : IsFold act μ ν c) (hk : IsInvariantKernel act K) (hm : IsInvariantKernel act M)
    (hfin : ∀ A B, mass act K A B ≠ ∞) (hω : ∀ h k, ω (h*k) = ω h + ω k)
    (hR : ∀ A B, R A B = ∫⁻ Y, K A Y * M Y B ∂μ)
    (A B : E) (hf : Cost z (u+v) f) :
    conv ν H Q A B ≤ c * (∑' g, R A (act g B) * ENNReal.ofReal (f (ω g))) := by
  rw [fold_chain hF hk hm hR A B (fun g => ENNReal.ofReal (f (ω g)))]
  exact lintegral_mono fun Y => (hH.bound A Y).product (hQ.bound Y B) (hfin A Y) hω hf

lemma Covers.chain [SFinite ν] (hH : Covers z u ω act K H) (hQ : Covers z v ω act M Q)
    (hF : IsFold act μ ν c) (hk : IsInvariantKernel act K) (hm : IsInvariantKernel act M)
    (hfin : ∀ A B, mass act K A B ≠ ∞) (hω : ∀ h k, ω (h*k) = ω h + ω k)
    (hR : ∀ A B, R A B = ∫⁻ Y, K A Y * M Y B ∂μ) :
    ∃ V, Covers z (u+v) ω act R V ∧ ∀ A B, c * V A B = conv ν H Q A B := by
  refine ⟨fun A B => conv ν H Q A B / c,
    ⟨(measurable_conv ν hH.meas hQ.meas).div_const _,?_⟩,
    fun _ _ => ENNReal.mul_div_cancel hF.ne_zero hF.ne_top⟩
  intro A B p hp
  rw [← ENNReal.mul_le_mul_iff_right hF.ne_zero hF.ne_top,
    ENNReal.mul_div_cancel hF.ne_zero hF.ne_top]
  exact hH.conv_le hQ hF hk hm hfin hω hR A B hp

end Bulk.Roll

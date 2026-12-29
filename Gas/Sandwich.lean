module

public import Gas.Orbit

/-!
# A bound at fixed endpoints of two consecutive arms

The second anchor is first lifted and only then summed out. This allows
a loss estimated with the middle point unlabelled but both anchors fixed
to be used in a product of conditional characteristic functions.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.Block

open Phase Cut

variable {G E : Type*} [Group G] [Countable G] [MeasurableSpace E]
  {act : G → E → E} {μ ν : Measure E} {c : ℝ≥0∞} {ℓ : E → ℝ}
  {K M R W : E → E → ℝ≥0∞}

theorem cut_credit (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K)
    (hM : IsInvariantKernel act M) (hℓ : Measurable ℓ) (A B : E)
    (hW : ∀ b, W A b ≤ ∫⁻ y, K A y * M y b *
      ENNReal.ofReal (loss (ℓ y - ℓ A - predict act ℓ K A y)) ∂μ) :
    c * mass act W A B ≤ conv ν (miss act ℓ K) (mass act M) A B := by
  let f := fun y => ENNReal.ofReal (loss (ℓ y - ℓ A - predict act ℓ K A y))
  have hf : Measurable f := (measurable_loss.comp ((hℓ.sub_const _).sub
    ((measurable_predict hF hK hℓ).comp measurable_prodMk_left))).ennreal_ofReal
  have hA := IsInvariantKernel.measurable_right hK.measurable A
  have hB (g : G) := IsInvariantKernel.measurable_left hM.measurable (act g B)
  have hm : Measurable fun y => K A y * f y * mass act M y B :=
    (hA.mul hf).mul (Measurable.tsum hB)
  have h : mass act W A B ≤ ∫⁻ y, K A y * f y * mass act M y B ∂μ := by
    simp only [mass,← ENNReal.tsum_mul_left]
    have hd (g : G) : Measurable fun y => K A y * f y * M y (act g B) := (hA.mul hf).mul (hB g)
    rw [lintegral_tsum fun g => (hd g).aemeasurable]
    refine ENNReal.tsum_le_tsum fun g => (hW (act g B)).trans_eq ?_
    exact lintegral_congr fun y => mul_right_comm _ _ _
  refine (mul_le_mul_right h c).trans_eq ?_
  rw [hF.fold _ hm]
  refine lintegral_congr fun Y => ?_
  simp only [f,predict_act hF,mass,hF.tsum_left' hM,ENNReal.tsum_mul_right]
  rfl

theorem coh_credit (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K)
    (hM : IsInvariantKernel act M) (hR : ∀ A B, R A B = ∫⁻ Y, K A Y * M Y B ∂μ)
    (hp : ∀ A B, mass act K A B ≠ ∞) (hq : ∀ A B, mass act M A B ≠ ∞)
    (hf : ∀ A B, mass act R A B ≠ ∞) (hℓ : Measurable ℓ)
    {ω : G → ℝ} (hω : ∀ g X, ℓ (act g X) = ℓ X + ω g) (A B : E)
    (hW : ∀ b, W A b ≤ ∫⁻ y, K A y * M y b *
      ENNReal.ofReal (loss (ℓ y - ℓ A - predict act ℓ K A y)) ∂μ) :
    mass act W A B + coh act ℓ R A B ≤ mass act R A B := by
  rw [← ENNReal.mul_le_mul_iff_right hF.ne_zero hF.ne_top,mul_add,mass_chain hF hK hM hR]
  refine (add_le_add (cut_credit hF hK hM hℓ A B hW)
    (coh_chain hF hK hM hR hp hq hf hℓ hω A B)).trans ?_
  refine (le_lintegral_add _ _).trans (lintegral_mono fun Y => ?_)
  apply le_trans (add_le_add le_rfl (mul_le_mul_right (coh_le (hq Y B) ℓ) _))
  rw [← add_mul,miss_add (hp A Y)]

end BoseGas2D.Gas.Block

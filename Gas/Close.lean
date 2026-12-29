module

public import Gas.Orbit

/-! # Closing a cut with a return phase that need not be a gradient -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.Block

open Phase Cut

variable {G E : Type*} [Group G] [Countable G] [MeasurableSpace E]
  {act : G → E → E} {μ ν : Measure E} {c : ℝ≥0∞}
  {K R : E → E → ℝ≥0∞} {φ : E → E → ℝ}

omit [Group G] [Countable G] in
theorem best_le {p : G → ℝ≥0∞} (hp : ∑' g, p g ≠ ∞) (x : G → ℝ) (a : ℝ) :
    spent p x (best (amp p x)) ≤ spent p x a := by
  rw [← ENNReal.add_le_add_iff_right (show peak p x ≠ ∞ from ENNReal.ofReal_ne_top),
    balance x hp]
  exact cover x hp a

/-- After folding the middle point, the entire return arc is an admissible predictor
for the first arc, separately for every return lift. -/
theorem close (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K)
    (hR : IsInvariantKernel act R) (hφ : Measurable (Function.uncurry φ))
    (hinv : ∀ g X Y, φ (act g X) (act g Y) = φ X Y)
    (A : E) (hf : ∀ Y, mass act K A Y ≠ ∞) (ha : φ A A = 0) :
    (∫⁻ y, K A y * ENNReal.ofReal (loss (φ A y - predict act (φ A) K A y)) *
      mass act R y A ∂μ) ≤
    ∑' g, ∫⁻ y, K A y * R y (act g A) *
      ENNReal.ofReal (loss (φ A y + φ y (act g A))) ∂μ := by
  let ℓ := φ A
  let D (y : E) (g : G) := ENNReal.ofReal (loss (ℓ y + φ y (act g A)))
  have hk := IsInvariantKernel.measurable_right hK.measurable A
  have hr (g : G) := IsInvariantKernel.measurable_left hR.measurable (act g A)
  have hl : Measurable ℓ := hφ.comp measurable_prodMk_left
  have hd (g : G) : Measurable (fun y => D y g) :=
    (measurable_loss.comp (hl.add (hφ.comp measurable_prodMk_right))).ennreal_ofReal
  have hm : Measurable (fun y => K A y * ENNReal.ofReal (loss (ℓ y - predict act ℓ K A y)) *
      mass act R y A) :=
    (hk.mul (measurable_loss.comp (hl.sub
      ((measurable_predict hF hK hl).comp measurable_prodMk_left))).ennreal_ofReal).mul
        (Measurable.tsum hr)
  have hs : (∑' g, ∫⁻ y, K A y * R y (act g A) * D y g ∂μ) =
      ∫⁻ y, K A y * ∑' g, R y (act g A) * D y g ∂μ := by
    have hd' (g : G) : Measurable fun y => K A y * R y (act g A) * D y g := (hk.mul (hr g)).mul (hd g)
    rw [← lintegral_tsum fun g => (hd' g).aemeasurable]
    exact lintegral_congr fun y => by simp only [← ENNReal.tsum_mul_left,mul_assoc]
  have hm' : Measurable (fun y => K A y * ∑' g, R y (act g A) * D y g) :=
    hk.mul (Measurable.tsum fun g => (hr g).mul (hd g))
  rw [hs,← ENNReal.mul_le_mul_iff_right hF.ne_zero hF.ne_top,hF.fold _ hm,hF.fold _ hm']
  refine lintegral_mono fun Y => ?_
  simp only [predict_act hF,mass,hF.tsum_left' hR,hF.tsum_left hR,← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, ENNReal.tsum_comm (f := fun h g =>
    K A (act h Y) * (R Y (act g A) * D (act h Y) (h*g)))]
  refine tsum_le_tsum fun g => ?_
  have hx := best_le (hf Y) (fun h => ℓ (act h Y) - ℓ A) (-φ Y (act g A))
  simp only [spent] at hx
  simp only [D,ℓ,hF.mul,hinv,sub_neg_eq_add,ha,sub_zero] at hx ⊢
  simp only [predict,ha,sub_zero,← mul_assoc,mul_right_comm _ (R Y (act g A)),ENNReal.tsum_mul_right]
  exact mul_le_mul_left hx _

variable [SFinite μ]

theorem collapse {Z : E → E → ℝ≥0∞} {F W : E → ℝ≥0∞}
    (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K) (hR : IsInvariantKernel act R)
    (hZ : ∀ X Y, Z X Y = ∫⁻ b, K X b * R b Y ∂μ) (A : E) (hm : Measurable F)
    (hW : ∀ b, W b ≤ ∫⁻ y, K A y * K y b * F y ∂μ) :
    (∫⁻ b, mass act R b A * W b ∂μ) ≤
      ∫⁻ y, K A y * F y * mass act Z y A ∂μ := by
  have hr : Measurable fun b => mass act R b A := (measurable_mass hF hR).comp measurable_prodMk_right
  have hk (y : E) := IsInvariantKernel.measurable_right hK.measurable y
  have hz (y : E) : mass act Z y A = ∫⁻ b, K y b * mass act R b A ∂μ := by
    have hd (g : G) : Measurable fun b => K y b * R b (act g A) :=
      (hk y).mul (IsInvariantKernel.measurable_left hR.measurable _)
    simp only [mass,hZ,← ENNReal.tsum_mul_left,lintegral_tsum fun g => (hd g).aemeasurable]
  refine le_trans (lintegral_mono fun b => (mul_le_mul_right (hW b) _).trans
    (lintegral_const_mul_le _ _)) ?_
  rw [lintegral_lintegral_swap]
  · refine lintegral_mono fun y => ?_
    have hd : Measurable fun b => K y b * mass act R b A := (hk y).mul hr
    rw [hz, ← lintegral_const_mul _ hd]
    exact le_of_eq (lintegral_congr fun b => by ring)
  · exact ((hr.comp measurable_fst).mul ((((hk A).comp measurable_snd).mul
      (hK.measurable.comp measurable_swap)).mul (hm.comp measurable_snd))).aemeasurable

theorem closed_cut {Z : E → E → ℝ≥0∞} {W : E → ℝ≥0∞}
    (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K) (hR : IsInvariantKernel act R)
    (hi : IsInvariantKernel act Z) (hZ : ∀ X Y, Z X Y = ∫⁻ b, K X b * R b Y ∂μ)
    (hφ : Measurable (Function.uncurry φ)) (hinv : ∀ g X Y, φ (act g X) (act g Y) = φ X Y)
    (A : E) (hf : ∀ Y, mass act K A Y ≠ ∞) (ha : φ A A = 0)
    (hW : ∀ b (g : E → ℝ), Measurable g → (∀ y k, g (act k y) = g y) →
      W b ≤ ∫⁻ y, K A y * K y b * ENNReal.ofReal (loss (φ A y - g y)) ∂μ) :
    (∫⁻ b, mass act R b A * W b ∂μ) ≤
      ∑' g, ∫⁻ y, K A y * Z y (act g A) *
        ENNReal.ofReal (loss (φ A y + φ y (act g A))) ∂μ := by
  have hl : Measurable (φ A) := hφ.comp measurable_prodMk_left
  have hp : Measurable (predict act (φ A) K A) :=
    (measurable_predict hF hK hl).comp measurable_prodMk_left
  refine le_trans ?_ (close hF hK hi hφ hinv A hf ha)
  exact collapse hF hK hR hZ A (measurable_loss.comp (hl.sub hp)).ennreal_ofReal
    (fun b => hW b _ hp (predict_act hF (φ A) A))

end BoseGas2D.Gas.Block

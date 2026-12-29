module

public import BoseGas2D.Gas.CutAbstract

/-!
# Conditional variance for concatenated arms

When an intermediate endpoint is retained only up to a group action, the two
lifts become independent. Forgetting the intermediate endpoint increases
conditional variance. The normalizing constant of the fold is kept explicit.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.Block

open Cut

def scatter {G : Type*} (p : G → ℝ≥0∞) (x : G → ℝ) : ℝ≥0∞ :=
  ∑' g, p g * ENNReal.ofReal ((x g - weightMean p x) ^ 2)

theorem scatter_add {G : Type*} (p q : G → ℝ≥0∞) (hp : ∑' g, p g ≠ ∞)
    (hq : ∑' g, q g ≠ ∞) (x y : G → ℝ) (z : ℝ) :
    scatter p x * (∑' k, q k) + (∑' h, p h) * scatter q y ≤
      ∑' k, q k * ∑' h, p h * ENNReal.ofReal ((x h + y k - z) ^ 2) := by
  calc _ ≤ scatter p x * (∑' k, q k) +
        (∑' h, p h) * ∑' k, q k * ENNReal.ofReal ((y k + (weightMean p x - z)) ^ 2) :=
          add_le_add le_rfl (mul_le_mul_right (tsum_sq_sub_weightMean_le q hq y _) _)
    _ = ∑' k, q k * (scatter p x +
        ENNReal.ofReal ((y k - z + weightMean p x) ^ 2) * (∑' h, p h)) := by
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          refine tsum_congr fun k => ?_
          rw [show y k + (weightMean p x - z) = y k - z + weightMean p x by ring]
          ring
    _ ≤ _ := by
          refine ENNReal.tsum_le_tsum fun k => mul_le_mul_right ?_ _
          simp_rw [add_sub_assoc]
          exact tsum_sq_sub_weightMean_add p hp x (y k - z)

variable {G E : Type*} [Group G] [Countable G] [MeasurableSpace E]

def mass (act : G → E → E) (K : E → E → ℝ≥0∞) (A B : E) : ℝ≥0∞ :=
  ∑' g, K A (act g B)

def noise (act : G → E → E) (ℓ : E → ℝ) (K : E → E → ℝ≥0∞) (A B : E) : ℝ≥0∞ :=
  scatter (fun g => K A (act g B)) fun g => ℓ (act g B) - ℓ A

variable {act : G → E → E} {μ ν : Measure E} {c : ℝ≥0∞} {ℓ : E → ℝ}
  {K M R : E → E → ℝ≥0∞}

theorem measurable_mass (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K) :
    Measurable (Function.uncurry (mass act K)) :=
  Measurable.tsum fun g =>
    hK.measurable.comp (measurable_fst.prodMk ((hF.measurable g).comp measurable_snd))

theorem measurable_noise (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K)
    (hℓ : Measurable ℓ) : Measurable (Function.uncurry (noise act ℓ K)) := by
  have hm := measurable_orbitMean hF.measurable hK.measurable hℓ
  refine Measurable.tsum fun g => ?_
  have hg : Measurable fun p : E × E => act g p.2 := (hF.measurable g).comp measurable_snd
  exact (hK.measurable.comp (measurable_fst.prodMk hg)).mul
    ((((hℓ.comp hg).sub (hℓ.comp measurable_fst)).sub hm).pow_const 2).ennreal_ofReal

theorem fold_chain (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K)
    (hM : IsInvariantKernel act M) (hR : ∀ A B, R A B = ∫⁻ Y, K A Y * M Y B ∂μ)
    (A B : E) (φ : G → ℝ≥0∞) :
    c * (∑' g, R A (act g B) * φ g) =
      ∫⁻ Y, ∑' k, M Y (act k B) * ∑' h, K A (act h Y) * φ (h * k) ∂ν := by
  have hKA := IsInvariantKernel.measurable_right hK.measurable A
  have hm : ∀ g, Measurable fun Y => M Y (act g B) :=
    fun _ => IsInvariantKernel.measurable_left hM.measurable _
  have hd : ∀ g, Measurable fun Y => K A Y * (M Y (act g B) * φ g) :=
    fun g => hKA.mul ((hm g).mul_const _)
  have he : (∑' g, R A (act g B) * φ g) =
      ∫⁻ Y, K A Y * ∑' g, M Y (act g B) * φ g ∂μ := by
    simp_rw [← ENNReal.tsum_mul_left]
    rw [lintegral_tsum fun g => (hd g).aemeasurable]
    refine tsum_congr fun g => ?_
    have h : Measurable fun Y => K A Y * M Y (act g B) := hKA.mul (hm g)
    rw [hR, ← lintegral_mul_const _ h]
    simp_rw [mul_assoc]
  have h : Measurable fun Y => K A Y * ∑' g, M Y (act g B) * φ g :=
    hKA.mul (Measurable.tsum fun g => (hm g).mul_const _)
  rw [he, hF.fold _ h]
  refine lintegral_congr fun Y => ?_
  simp_rw [hF.tsum_left hM, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun k => tsum_congr fun h => mul_left_comm _ _ _

theorem mass_chain (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K)
    (hM : IsInvariantKernel act M) (hR : ∀ A B, R A B = ∫⁻ Y, K A Y * M Y B ∂μ)
    (A B : E) :
    c * mass act R A B = ∫⁻ Y, mass act K A Y * mass act M Y B ∂ν := by
  simpa only [mass, mul_one, ENNReal.tsum_mul_right, mul_comm] using
    fold_chain hF hK hM hR A B fun _ => 1

theorem noise_chain (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K)
    (hM : IsInvariantKernel act M) (hR : ∀ A B, R A B = ∫⁻ Y, K A Y * M Y B ∂μ)
    (hp : ∀ A B, mass act K A B ≠ ∞) (hq : ∀ A B, mass act M A B ≠ ∞)
    {ω : G → ℝ} (hω : ∀ g X, ℓ (act g X) = ℓ X + ω g) (A B : E) :
    (∫⁻ Y, noise act ℓ K A Y * mass act M Y B + mass act K A Y * noise act ℓ M Y B ∂ν) ≤
      c * noise act ℓ R A B := by
  let z := orbitMean act R ℓ A B
  refine le_trans ?_ (fold_chain hF hK hM hR A B
    (fun g => ENNReal.ofReal ((ℓ (act g B) - ℓ A - z) ^ 2))).ge
  refine lintegral_mono fun Y => ?_
  refine (scatter_add (fun g => K A (act g Y)) (fun g => M Y (act g B))
    (hp A Y) (hq Y B) (fun g => ℓ (act g Y) - ℓ A) (fun g => ℓ (act g B) - ℓ Y) z).trans ?_
  refine le_of_eq (tsum_congr fun k => congrArg (M Y (act k B) * ·) (tsum_congr fun h => ?_))
  simp only [hF.mul, hω]
  congr 3
  ring

end BoseGas2D.Gas.Block

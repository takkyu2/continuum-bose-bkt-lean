module

public import Gas.Coherence
public import Gas.Scatter
public import Gas.Trace

/-! # Angular prediction given only the orbit of an endpoint -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.Block

open Phase Cut

variable {G E : Type*} [Group G] [Countable G] [MeasurableSpace E]
  {act : G → E → E} {μ ν : Measure E} {c : ℝ≥0∞} {ℓ : E → ℝ}
  {K M R : E → E → ℝ≥0∞}

def predict (act : G → E → E) (ℓ : E → ℝ) (K : E → E → ℝ≥0∞) (A B : E) : ℝ :=
  best (amp (fun g => K A (act g B)) (fun g => ℓ (act g B) - ℓ A))

def coh (act : G → E → E) (ℓ : E → ℝ) (K : E → E → ℝ≥0∞) (A B : E) : ℝ≥0∞ :=
  peak (fun g => K A (act g B)) (fun g => ℓ (act g B) - ℓ A)

def miss (act : G → E → E) (ℓ : E → ℝ) (K : E → E → ℝ≥0∞) (A B : E) : ℝ≥0∞ :=
  spent (fun g => K A (act g B)) (fun g => ℓ (act g B) - ℓ A) (predict act ℓ K A B)

theorem miss_add {A B : E} (hf : mass act K A B ≠ ∞) (ℓ : E → ℝ) :
    miss act ℓ K A B + coh act ℓ K A B = mass act K A B :=
  balance _ hf

theorem coh_le {A B : E} (hf : mass act K A B ≠ ∞) (ℓ : E → ℝ) :
    coh act ℓ K A B ≤ mass act K A B :=
  le_of_add_le_right (miss_add hf ℓ).le

omit [Countable G] in
theorem predict_act (hF : IsFold act μ ν c) (ℓ : E → ℝ) (A y : E) (k : G) :
    predict act ℓ K A (act k y) = predict act ℓ K A y := by
  unfold predict amp
  rw [← (Equiv.mulRight k).tsum_eq fun g =>
    ((K A (act g y)).toReal : ℂ) * wave (ℓ (act g y) - ℓ A)]
  simp_rw [Equiv.coe_mulRight,hF.mul]

theorem measurable_amp (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K) (hℓ : Measurable ℓ) :
    Measurable (fun p : E × E =>
      amp (fun g => K p.1 (act g p.2)) (fun g => ℓ (act g p.2) - ℓ p.1)) := by
  refine Measurable.tsum fun g => ?_
  have hg : Measurable fun p : E × E => act g p.2 := (hF.measurable g).comp measurable_snd
  have h1 : Measurable fun p : E × E => K p.1 (act g p.2) :=
    hK.measurable.comp (measurable_fst.prodMk hg)
  exact (Complex.measurable_ofReal.comp h1.ennreal_toReal).mul
    (wave_continuous.measurable.comp ((hℓ.comp hg).sub (hℓ.comp measurable_fst)))

theorem measurable_predict (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K)
    (hℓ : Measurable ℓ) : Measurable (Function.uncurry (predict act ℓ K)) :=
  best_measurable.comp (measurable_amp hF hK hℓ)

theorem measurable_coh (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K)
    (hℓ : Measurable ℓ) : Measurable (Function.uncurry (coh act ℓ K)) :=
  (measurable_amp hF hK hℓ).norm.ennreal_ofReal

theorem coh_chain (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K)
    (hM : IsInvariantKernel act M) (hR : ∀ A B, R A B = ∫⁻ Y, K A Y * M Y B ∂μ)
    (hp : ∀ A B, mass act K A B ≠ ∞) (hq : ∀ A B, mass act M A B ≠ ∞)
    (hf : ∀ A B, mass act R A B ≠ ∞) (hℓ : Measurable ℓ)
    {ω : G → ℝ} (hω : ∀ g X, ℓ (act g X) = ℓ X + ω g) (A B : E) :
    c * coh act ℓ R A B ≤ conv ν (coh act ℓ K) (coh act ℓ M) A B := by
  let a := predict act ℓ R A B
  have ht : c * miss act ℓ R A B ≠ ∞ :=
    ENNReal.mul_ne_top hF.ne_top (ne_top_of_le_ne_top (hf A B)
      (le_of_add_le_left (miss_add (hf A B) ℓ).le))
  have hd : Measurable fun Y => coh act ℓ K A Y * coh act ℓ M Y B :=
    ((measurable_coh hF hK hℓ).comp measurable_prodMk_left).mul
      ((measurable_coh hF hM hℓ).comp measurable_prodMk_right)
  rw [← ENNReal.add_le_add_iff_left ht, ← mul_add, miss_add (hf A B), mass_chain hF hK hM hR]
  unfold miss spent conv
  rw [fold_chain hF hK hM hR, ← lintegral_add_right _ hd]
  refine lintegral_mono fun Y => ?_
  refine (cover_prod (fun g => ℓ (act g Y) - ℓ A) (fun g => ℓ (act g B) - ℓ Y)
    (hp A Y) (hq Y B) a).trans_eq ?_
  refine congrArg (· + _) (tsum_congr fun k => congrArg (M Y (act k B) * ·)
    (tsum_congr fun h => ?_))
  unfold a
  simp only [hF.mul,hω]
  congr 3
  ring

end BoseGas2D.Gas.Block

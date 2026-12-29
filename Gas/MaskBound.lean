module

public import Gas.Bundles

/-! # Sparse flags give the required average circular loss -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.Phase

open Planar FlagMix

def MaskBound (k : ℕ) [NeZero k] (M : ℕ) (p q δ : ℝ) : Prop :=
  ∀ w : Finset (Vertex k) → ℝ≥0∞, ∑ F, w F ≠ ⊤ →
    (∀ U : Finset (Vertex k), ∑ F with U ⊆ F, w F ≤ ENNReal.ofReal (q ^ U.card) * ∑ F, w F) →
    ∀ z : Plane, |z 0| ≤ 1/2 → ∀ b : ℕ,
      ENNReal.ofReal ((1-δ)*(1-rate z ^ b)) * ∑ F, w F ≤
        ∑ F, w F * ENNReal.ofReal (worstMean p F (charge M b z))

theorem mask_bound :
    ∃ (M : ℕ) (p q : ℝ), 1 ≤ M ∧ 0 < p ∧ p < 1 ∧ 0 < q ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ k₀ : ℕ,
        ∀ (k : ℕ) [NeZero k], k₀ ≤ k → MaskBound k M p q δ := by
  obtain ⟨M,p,hM,hp,hp1,H⟩ := charge_mean
  refine ⟨M,p/2,(p/2)^2,hM,by positivity,by linarith,by positivity,fun δ hd hd1 => ?_⟩
  obtain ⟨k₀,hk₀⟩ := H δ hd
  refine ⟨k₀,fun k _ hk w hw hrare z hz b => ?_⟩
  have hs := rate_bounds hz
  have hi : 0 ≤ 1 - rate z ^ b := sub_nonneg.mpr (pow_le_one₀ hs.1 hs.2)
  refine ofReal_mul_sum_le hw (mul_nonneg (sub_nonneg.mpr hd1) hi) ?_
  exact le_sum_worstMean (by positivity : 0 ≤ p/2) (by linarith) (by linarith : 2*(p/2) ≤ p)
    (charge M b z) (fun μ _ hμ => hk₀ k hk μ hμ z hz b) (fun F => ENNReal.toReal_nonneg)
    (fun U => toReal_rare (by positivity) hw U (hrare U))

theorem cap {k : ℕ} [NeZero k] {p : ℝ} (hp : 0 ≤ p) (F : Finset (Vertex k))
    (M b : ℕ) {z : Plane} (hz : |z 0| ≤ 1/2) :
    worstMean p F (charge M b z) ≤ 1-rate z ^ b := by
  let μ := Measure.dirac (fun _ => false : Mask k)
  have h : worstMean p F (charge M b z) ≤ ∫ m, charge M b z m ∂μ := by
    refine csInf_le ?_ ⟨μ,isFlagLaw_dirac hp F,rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨ν,_,rfl⟩
    exact integral_nonneg fun m => (charge_bounds hz M b m).1
  unfold μ at h
  rw [integral_dirac] at h
  exact h.trans (charge_bounds hz M b _).2

end BoseGas2D.Gas.Phase

module

public import Bulk.TwistTail
public import Bulk.FlagMix

/-! # Pay for four outgoing directions at every flagged vertex -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal



open Bulk.Cubic Bulk.FlagMix BoseGas2D.Gas.Phase

def MaskBound (k : ℕ) [NeZero k] (M b : ℕ) (p q δ : ℝ) : Prop :=
  ∀ w : Finset (Vertex k) → ℝ≥0∞, ∑ F, w F ≠ ⊤ →
    (∀ U : Finset (Vertex k), ∑ F with U ⊆ F, w F ≤ ENNReal.ofReal (q ^ U.card) * ∑ F, w F) →
    ∀ (z : Space) (a : Fin 3), |z a| ≤ 1/2 →
      ENNReal.ofReal ((1-δ)*(1-rate (pole z a) ^ (b*(k/2)))) * ∑ F, w F ≤
        ∑ F, w F * ENNReal.ofReal (worstMean p F (charge M b z a))

theorem tail_le {T : ℝ} (hT : 0 < T) (b n : ℕ) : tail T b n ≤ 1 := by
  unfold tail
  have he : Real.exp (-((b*(n/2) : ℕ):ℝ)/T) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hT.le)
  linarith

theorem mask_uniform :
    ∃ (M : ℕ) (p q : ℝ), 1 ≤ M ∧ 0 < p ∧ p < 1 ∧ 0 < q ∧
      ∀ T : ℝ, 0 < T → ∀ B : ℕ, ∃ k₀ : ℕ,
        ∀ (b k : ℕ) [NeZero k], k₀ ≤ k → MaskBound k M b p q (tail T B k) := by
  obtain ⟨M,p,hM,hp,hp1,H⟩ := charge_mean
  refine ⟨M,p/2,(p/2)^4,hM,by positivity,by linarith,by positivity,fun T hT B => ?_⟩
  obtain ⟨k₀,hk₀⟩ := H T B
  refine ⟨k₀,fun b k _ hk w hw hrare z a hz => ?_⟩
  have hs := rate_bounds (show |pole z a 0| ≤ 1/2 by simpa using hz)
  have hi : 0 ≤ 1 - rate (pole z a) ^ (b*(k/2)) := sub_nonneg.mpr (pow_le_one₀ hs.1 hs.2)
  refine ofReal_mul_sum_le hw (mul_nonneg (sub_nonneg.mpr (tail_le hT B k)) hi) ?_
  exact le_sum_worstMean (by positivity : 0 ≤ p/2) (by linarith) (by linarith : 2*(p/2) ≤ p)
    (charge M b z a) (fun μ _ hμ => hk₀ b k hk μ hμ z a hz) (fun F => ENNReal.toReal_nonneg)
    (fun U => toReal_rare (by positivity) hw U (hrare U))

theorem mask_bound :
    ∃ (M : ℕ) (p q : ℝ), 1 ≤ M ∧ 0 < p ∧ p < 1 ∧ 0 < q ∧
      ∀ T : ℝ, 0 < T → ∀ b : ℕ, ∃ k₀ : ℕ,
        ∀ (k : ℕ) [NeZero k], k₀ ≤ k → MaskBound k M b p q (tail T b k) := by
  obtain ⟨M,p,q,hM,hp,hp1,hq,h⟩ := mask_uniform
  refine ⟨M,p,q,hM,hp,hp1,hq,fun T hT b => ?_⟩
  obtain ⟨k₀,hk₀⟩ := h T hT b
  exact ⟨k₀,hk₀ b⟩

theorem cap {k : ℕ} [NeZero k] {p : ℝ} (hp : 0 ≤ p) (F : Finset (Vertex k))
    (M b : ℕ) {z : Space} {a : Fin 3} (hz : |z a| ≤ 1/2) :
    worstMean p F (charge M b z a) ≤ 1-rate (pole z a) ^ (b*(k/2)) := by
  let μ := Measure.dirac (fun _ => false : Mask k)
  have h : worstMean p F (charge M b z a) ≤ ∫ m, charge M b z a m ∂μ := by
    refine csInf_le ?_ ⟨μ,isFlagLaw_dirac hp F,rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨ν,_,rfl⟩
    exact integral_nonneg fun m => (charge_bounds hz M b m).1
  unfold μ at h
  rw [integral_dirac] at h
  exact h.trans (charge_bounds hz M b _).2

end Bulk.Vector

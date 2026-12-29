module

public import Bulk.ShiftMean

/-! # Mixing the flagged laws preserves a uniform share -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open Finset Classical
open MeasureTheory Bulk.Cubic Bulk.FlagMix
open scoped ENNReal

def Mix (k : ℕ) [NeZero k] (M : ℕ) (p q : ℝ) : Prop :=
  ∀ w : Finset (Vertex k) → ℝ≥0∞, ∑ F, w F ≠ ⊤ →
    (∀ U : Finset (Vertex k), ∑ F with U ⊆ F, w F ≤ ENNReal.ofReal (q ^ U.card) * ∑ F, w F) →
    ∀ (z : Space) (u : ℕ), 1/2 ≤ factor (k/6) u →
      ENNReal.ofReal (share/2) * ∑ F, w F ≤
        ∑ F, w F * ENNReal.ofReal (worstMean p F (budget M u z))

theorem mix :
    ∃ (M : ℕ) (p q : ℝ) (k₀ : ℕ), 1 ≤ M ∧ 0 < p ∧ p < 1 ∧ 0 < q ∧
      ∀ (k : ℕ) [NeZero k], k₀ ≤ k → Mix k M p q := by
  obtain ⟨M,p,k₀,hM,hp,hp1,H⟩ := budget_mean
  refine ⟨M,p/2,(p/2)^4,k₀,hM,by positivity,by linarith,by positivity,
    fun k _ hk w hw hrare z u hu => ?_⟩
  refine ofReal_mul_sum_le hw (half_pos share_pos).le ?_
  exact le_sum_worstMean (by positivity : 0 ≤ p/2) (by linarith) (by linarith : 2*(p/2) ≤ p)
    (budget M u z) (fun μ _ hμ => H k hk μ hμ z u hu) (fun F => ENNReal.toReal_nonneg)
    (fun U => toReal_rare (by positivity) hw U (hrare U))

end Bulk.RelayShift

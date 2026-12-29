module

public import Bulk.Model

/-! # Finite range for every image of a pair -/

public section
open scoped ENNReal
namespace Bulk

lemma pair_outside {v : Space → ℝ≥0∞} {R L : ℝ} (hR : ∀ z, R < ‖z‖ → v z = 0)
    {z : Space} (hz : R < torusNorm L z) : pairValue v L z = 0 := by
  unfold pairValue
  refine ENNReal.tsum_eq_zero.mpr fun w => ?_
  have hw : R < ‖z + period L w‖ := hz.trans_le
    (ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩ w)
  rw [hR _ hw,hR _ (by rw [norm_neg];exact hw)]
  simp

end Bulk

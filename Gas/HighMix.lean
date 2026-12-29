module

public import Gas.HighRare

/-! # Random translation preserves obstructions even after conditioning -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sparse

open MeasureTheory Finset Planar Rates Filter
open scoped ENNReal
variable {n : ℕ} [NeZero n] {p : ℝ}

variable {μ : Measure (Mask n)} [IsProbabilityMeasure μ] {B : Set (Mask n)}

lemma mix_support (μ : Measure (Mask n)) [IsProbabilityMeasure μ] (B : Set (Mask n)) :
    ∀ᵐ m ∂mix μ B, ∃ x m', m' ∈ B ∧ m = shift x m' := by
  have he : ∀ x : ZMod n, Measurable (shift x) := fun _ => measurable_of_finite _
  rw [ae_iff, mix, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun x _ => ?_)
  rw [Measure.map_apply (he _) (Set.toFinite _).measurableSet,
    Measure.restrict_apply (Set.toFinite _).measurableSet]
  refine measure_mono_null (t := ∅) ?_ measure_empty
  rintro m ⟨hbad,hm⟩
  exact hbad ⟨x,m,hm,rfl⟩


lemma freq_rare {q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hμ : ErasureBound q μ)
    (hB : q ≤ μ.real B*p) (S : Finset (Edge n)) :
    ∫ m in B, freq S m ∂μ ≤ μ.real B * (4*p)^S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · refine (integral_mono (μ := μ.restrict B) Integrable.of_finite Integrable.of_finite
      (freq_one ∅)).trans ?_
    simp
  have h : μ.real B ≤ 1 := measureReal_le_one
  refine (setIntegral_le_integral Integrable.of_finite (.of_forall fun m => ?_)).trans
    ((freq_int hμ S).trans ?_)
  · exact div_nonneg (sum_nonneg fun _ _ => monomial_nonneg _ _) (Nat.cast_nonneg _)
  refine le_trans (pow_le_pow_left₀ hq hB _) ?_
  rw [mul_pow]
  exact mul_le_mul (pow_le_of_le_one measureReal_nonneg h hs.card_pos.ne')
    (pow_le_pow_left₀ hp.le (by linarith : p ≤ 4*p) _) (by positivity) measureReal_nonneg

end BoseGas2D.Gas.Sparse
